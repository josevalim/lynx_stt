import SetTT.Kernel

/-!
# Examples
-/

namespace SetTT.Examples
open SetTT

/-! ## Booleans and overloading -/

def tt : Ty := .atom "true"
def ff : Ty := .atom "false"
def bool : Ty := .or tt ff

/-- `not x = case x of true -> false; _ -> true` -/
def notTm : Tm := lam (.case (.var 0) (.atom "true") (.atom "false") (.atom "true"))

/-- `not` has the intersection type `(true → false) ∧ (false → true)`. -/
def notTF : D := .lam tt (.case 0 (.atom "true") (.atom "false") (.absurd 0 (.atom "true") ff) ff)
def notFT : D := .lam ff (.case 0 (.atom "true") (.absurd 0 (.atom "false") tt) (.atom "true") tt)

def notTy : Ty := .and (.arr tt ff) (.arr ff tt)

#eval infer [] (.andI notTF notFT)

/-- `not : bool → bool`, by subsumption from its intersection type. -/
def notD : D := .sub (.andI notTF notFT) (.arr bool bool)

/-- `∀ b : bool. not (not b) = b` -/
def notNotTy : Ty := .all bool (.eq (.app notTm (.app notTm (.var 0))) (.var 0))

/-- By cases on `b`: in each branch, `b` is known to be a singleton atom, so the kernel evaluates
`not (not b)` with occurrence typing, and the singleton type of `b` makes it equal to the atom. -/
def notNotD : D :=
  .allIntro bool (.case 0 (.atom "true")
    (.trans (.conv (.app notD (.app notD (.var 0))) (.atom "true")) (.symm (.atomEq (.var 0) "true")))
    (.trans (.conv (.app notD (.app notD (.var 0))) (.atom "false")) (.symm (.atomEq (.var 0) "false")))
    (.eq (.app notTm (.app notTm (.var 0))) (.var 0)))

#eval infer [] notNotD
#eval check [] notNotD notNotTy

/-! ## Natural numbers and induction -/

/-- `nat = μX. zero ∨ {succ, X}`: an inductive type is a recursive type of tagged tuples. -/
def nat : Ty := .mu (.or (.atom "zero") (.prod (.atom "succ") (.tvar 0)))

def zero : Tm := .atom "zero"

/-- `add m n`, by recursion on `n`:
`add = fn m -> fix self(n) -> case n of zero -> m; _ -> {succ, self(elem(n, 1))}` -/
def addTm : Tm :=
  lam (.fix (.case (.var 1) (.atom "zero") (.var 2) (.pair (.atom "succ") (.app (.var 0) (.snd (.var 1))))))

/-- The argument of a recursive call: the tail of the argument (variable 1), which is smaller. -/
def predArg : D :=
  .refineIntro (.lt (.var 0) (.var 2)) (.snd (.var 1) (.atom "succ") nat) (.ltSnd (.var 1))

/-- `add : nat → nat → nat`. Termination: the recursive call is on a smaller value. -/
def addD : D :=
  .lam nat (.fix nat nat
    (.case 1 (.atom "zero")
      (.var 2)
      (.pair (.atom "succ") (.app (.var 0) predArg))
      nat))

#eval infer [] addD

def add0 (n : Tm) : Tm := .app (.app addTm zero) n
def add0D (d : D) : D := .app (.app addD (.atom "zero")) d

/-- `∀ n : nat. add 0 n = n` -/
def zeroAddTy : Ty := .all nat (.eq (add0 (.var 0)) (.var 0))

/-- By induction: a recursive function from `n : nat` to proofs of `add 0 n = n`. -/
def zeroAddD : D :=
  .allArr (.fix nat (.eq (add0 (.var 0)) (.var 0))
    (.case 1 (.atom "zero")
      -- n = zero: `add 0 n` evaluates to zero, and n is zero by its type.
      (.trans (.conv (add0D (.var 1)) zero) (.symm (.atomEq (.var 1) "zero")))
      -- n = {succ, m}: `add 0 n` evaluates to `{succ, add 0 m}`, which is `{succ, m}` by the
      -- induction hypothesis (the recursive call on m), which is n.
      (.trans
        (.rewrite (.app (.var 0) predArg)
          (.conv (add0D (.var 1)) (.pair (.atom "succ") (add0 (.snd (.var 1)))))
          (.eq (add0 (.var 2)) (.pair (.atom "succ") (.var 0))))
        (.rewrite (.atomEq (.fst (.var 1) (.atom "succ") nat) "succ") (.eta (.var 1))
          (.eq (.pair (.var 0) (.snd (.var 2))) (.var 2))))
      (.eq (add0 (.var 1)) (.var 1))))

#eval infer [] zeroAddD
#eval check [] zeroAddD zeroAddTy

/-! ## Set-theoretic reasoning -/

/-- No confusion: `∀ n : nat. {succ, n} ≠ zero`, because the types of the two sides are
disjoint. -/
def noConfTy : Ty := .all nat (.not (.eq (.pair (.atom "succ") (.var 0)) zero))
def noConfD : D := .allIntro nat (.neq (.pair (.atom "succ") (.var 0)) (.atom "zero"))

/-- Excluded middle: propositions form the Boolean algebra of types, so `P ∨ ¬P` is the top
type, and the subtyping algorithm proves it. -/
def emTy : Ty := .all nat (.or (.eq (.var 0) zero) (.not (.eq (.var 0) zero)))
def emD : D := .allIntro nat (.sub (.atom "ok") (.or (.eq (.var 0) zero) (.not (.eq (.var 0) zero))))

/-- Case analysis by occurrence typing: `∀ n : nat. n = zero ∨ elem(n, 0) = succ`. -/
def tagTy : Ty := .all nat (.or (.eq (.var 0) zero) (.eq (.fst (.var 0)) (.atom "succ")))
def tagD : D :=
  .allIntro nat (.case 0 (.atom "zero")
    (.sub (.atomEq (.var 0) "zero") (.or (.eq (.var 0) zero) (.eq (.fst (.var 0)) (.atom "succ"))))
    (.sub (.atomEq (.fst (.var 0) (.atom "succ") nat) "succ")
      (.or (.eq (.var 0) zero) (.eq (.fst (.var 0)) (.atom "succ"))))
    (.or (.eq (.var 0) zero) (.eq (.fst (.var 0)) (.atom "succ"))))

/-- Modus ponens is subtyping: `P ∧ (P ⇒ Q) ≤ Q`. With hypotheses `x : nat`, `h₁ : x = zero`,
`h₂ : x = zero ⇒ add 0 x = x`, the kernel concludes `add 0 x = x` from the context alone. -/
def mpCtx : Ctx :=
  [.impl (.eq (.var 1) zero) (.eq (add0 (.var 1)) (.var 1)), .eq (.var 0) zero, nat]
def mpD : D := .sub (.atom "ok") (.eq (add0 (.var 2)) (.var 2))

/-! ## Checking in the Lean kernel

The kernel is a Lean function, so Lean's own kernel can run it: `decide` checks these proofs
without trusting the compiler. -/

theorem notNot_ok : check [] notNotD notNotTy = true := by decide
theorem zeroAdd_ok : check [] zeroAddD zeroAddTy = true := by decide
theorem noConf_ok : check [] noConfD noConfTy = true := by decide
theorem em_ok : check [] emD emTy = true := by decide
theorem tag_ok : check [] tagD tagTy = true := by decide
theorem mp_ok : check mpCtx mpD (.eq (add0 (.var 2)) (.var 2)) = true := by decide

theorem natV_data : ∀ k, (natV k).isData
  | 0 => rfl
  | k + 1 => by simp [natV, Val.isData, natV_data k]

/-- A proof checked by the kernel is a fact about programs: adding a natural number to zero
evaluates to that number. -/
theorem zeroAdd_eval (u : Val) (hu : den nat (fun _ => .atom "") η₀ u) :
    Eval (.app (.app addTm zero) u.tm) u := by
  have h := check_true zeroAdd_ok rfl η₀ closedEnv_η₀ (.atom "ok") u hu
  obtain ⟨v, w, ea, eb, hvw⟩ := h
  simp only [Tm.close, Tm.subst, scons_zero] at eb
  cases Eval.tm_iff.mp eb
  obtain ⟨k, rfl⟩ := (den_natTy _ η₀ u).mp hu
  have : v = natV k := (Bisim.data _ _ (natV_data k) (Bisim.symm 1 _ _ (hvw 1))).symm
  subst this
  simpa [Tm.close, Tm.subst, add0, addTm, lam, zero, Tm.shift, Tm.rename, ups, scons, upr] using ea
