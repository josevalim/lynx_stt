import SetTT.ExamplesUniverse

/-!
# Examples: the logic

Each section exercises one extension of the kernel.
-/

namespace SetTT.Examples
open SetTT

def ty? (Γ : Ctx) (d : D) : Option Ty := (infer Γ d).map (·.2)

/-! ## Dependent pairs -/

/- `Σ (A : U₀). A`: unpacking a package gives an element of its type. -/
def unpackD : D := .lam pointedTy (.sndDep (.var 0))

/-! ## Implication -/

/-- Contraposition, `(P → Q) → ¬Q → ¬P`, for `P = (x = zero)` and `Q = (add 0 x = x)`, by
introducing the hypotheses as variables of their types: the subtyping algorithm concludes. -/
def P₀ : Ty := .eq (.var 0) zero
def Q₀ : Ty := .eq (add0 (.var 0)) (.var 0)
def contraTy : Ty := .all nat (.all (.all P₀ Q₀.shift) (.all (.not Q₀.shift) (.not P₀.shift.shift)))
def contraD : D :=
  .allIntro nat (.allIntro (.all P₀ Q₀.shift) (.allIntro (.not Q₀.shift) (.sub (.atom "ok") (.not P₀.shift.shift))))

/-! ## Deciding closed propositions -/


/-! ## Arithmetic and guards -/

def le (a b : Tm) : Ty := .eq (.prim .le a b) (.atom "true")
def lt (a b : Tm) : Ty := .eq (.prim .lt a b) (.atom "true")

/-- `∀ a b : int. a ≤ b → a < b + 1`, by linear arithmetic. -/
def ltSuccTy : Ty := .all .int (.all .int (.all (le (.var 1) (.var 0)) (lt (.var 2) (.prim .add (.var 1) (.int 1)))))
def ltSuccD : D :=
  .allIntro .int (.allIntro .int (.allIntro (le (.var 1) (.var 0))
    (.linarith (lt (.var 2) (.prim .add (.var 1) (.int 1))) (.var 2) (.prim .add (.var 1) (.int 1)) [1, 1])))

/-- `max a b = case a ≤ b of true -> b; _ -> a`, with a guard. -/
def maxTm : Tm := lam (lam (tlet (.prim .le (.var 1) (.var 0)) (.case (.var 0) (.atom "true") (.var 1) (.var 2))))
def maxD : D :=
  .lam .int (.lam .int (.tlet (.prim .le (.var 1) (.var 0))
    (.case 0 (.atom "true") (.var 1) (.var 2) .int)))


def maxOf (a b : Tm) : Tm := .app (.app maxTm a) b
def maxOfD (da db : D) : D := .app (.app maxD da) db

/-- `∀ a b : int. a ≤ max a b`: by cases on the guard. In each branch, the outcome of the guard is
a hypothesis, conversion evaluates `max` with it, and linear arithmetic concludes. -/
def leMaxTy : Ty := .all .int (.all .int (le (.var 1) (maxOf (.var 1) (.var 0))))
def leMaxD : D :=
  .allIntro .int (.allIntro .int
    (.tlet (.prim .le (.var 1) (.var 0))
      (.case 0 (.atom "true")
        -- `a ≤ b`: `max a b` is `b`.
        (.haveP (.trans (.symm (.ofSing (.sub (.var 0) (.sing (.prim .le (.var 2) (.var 1)))))) (.atomEq (.var 0) "true"))
          (.trans (.conv (.prim .le (.var 3) (maxOfD (.var 3) (.var 2))) (.prim .le (.var 3) (.var 2))) (.var 0)))
        -- `b < a`: `max a b` is `a`.
        (.haveP (.trans (.symm (.ofSing (.sub (.var 0) (.sing (.prim .le (.var 2) (.var 1)))))) (.atomEq (.var 0) "false"))
          (.trans (.conv (.prim .le (.var 3) (maxOfD (.var 3) (.var 2))) (.prim .le (.var 3) (.var 3)))
            (.linarith (le (.var 3) (.var 3)) (.var 3) (.var 3) [0, 1])))
        (le (.var 2) (maxOf (.var 2) (.var 1))))))


/-! ## Predicates as propositions -/

/-- `∀ (P : nat → U₀). (∀ n. P n) → P zero`, where `holds (P n)` is the proposition that `P n`
is inhabited. -/
def instTy : Ty :=
  .all (.arr natTy (.univ 0)) (.all (.all natTy (.holds (.app (.var 1) (.var 0)))) (.holds (.app (.var 1) zero)))
def instD : D :=
  .allIntro (.arr natTy (.univ 0)) (.allIntro (.all natTy (.holds (.app (.var 1) (.var 0))))
    (.allElim (.var 0) (.atom "zero")))

/-! ## Inductive predicates -/

/-- Even numbers, as the least fixpoint of their rules. -/
def evenBody : Ty := .or (.atom "zero") (.prod (.atom "succ") (.prod (.atom "succ") (.tvar 0)))
def evenTy : Ty := .lfp evenBody
def zeroEvenD : D := .lfpFold evenBody (.atom "zero")
def twoEvenD : D := .lfpFold evenBody (.pair (.atom "succ") (.pair (.atom "succ") zeroEvenD))
/-- Rule induction: even numbers are natural numbers. -/
def evenNatD : D := .lam evenTy (.lfpInd (.var 0) natTy (.sub (.var 0) natTy))

/-! ## Mutual recursion -/

/-- Lists of even and odd lengths, and even and odd numbers. -/
def evenL : Ty := .mu (.or (.atom "nil") (.prod .any (.prod .any (.tvar 0))))
def oddL : Ty := .prod .any evenL
def evenN : Ty := .mu (.or (.atom "zero") (.prod (.atom "succ") (.prod (.atom "succ") (.tvar 0))))
def oddN : Ty := .prod (.atom "succ") evenN

/-- `length : (evenL → evenN) ∧ (oddL → oddN)`: one recursive function, whose recursive call goes
through the other arrow. Intersection types make mutual specifications. -/
def lengthEOD (_A B A' B' : Ty) (dead : Bool) : D :=
  .case 1 (.atom "nil")
    (if dead then .absurd 1 (.atom "zero") B.shift else .sub (.atom "zero") B.shift)
    (.sub (.pair (.atom "succ")
      (.app (.sub (.var 0) (.arr (A'.shift.smaller 0).shift (B'.rename (upr Nat.succ)).shift))
        (.refineIntro (.lt (.var 0) (.var 2)) (.snd (.var 1) .any A') (.ltSnd (.var 1))))) B.shift)
    B.shift
def lengthEO : D :=
  .fix2 evenL evenN oddL oddN (lengthEOD evenL evenN oddL oddN false) (lengthEOD oddL oddN evenL evenN true)

/-! ## Impredicative quantification -/

/-- The polymorphic identity of System F, `∀X. X → X`, over all sets of values. -/
def polyIdD : D := .allTIntro (.lam (.tvar 0) (.var 0))

/-- Leibniz equality: equal values belong to the same sets, `a = b → ∀X. a ∈ X → b ∈ X`. -/
def memT (t : Tm) : Ty := .ex (.tvar 0) (.eq (.var 0) t.shift)
def leibnizTy : Ty :=
  .all natTy (.all natTy (.all (.eq (.var 1) (.var 0)) (.allT (.all (memT (.var 2)) (memT (.var 2))))))
def leibnizD : D :=
  .allIntro natTy (.allIntro natTy (.allIntro (.eq (.var 1) (.var 0))
    (.allTIntro (.allIntro (memT (.var 2))
      (.rewrite (.var 1) (.var 0) (.ex (.tvar 0) (.eq (.var 0) (.var 1))))))))

/-! ## Choice over the naturals -/

def isTwo : Tm := lam (.prim .eqv (.var 0) two)
def isTwoD : D := .lam natTy (.prim .eqv (.var 0) (.sub (.pair (.atom "succ") (.pair (.atom "succ") (.atom "zero"))) natTy))
def twoExists : D :=
  .exIntro natTy (.eq (.app isTwo.shift (.var 0)) (.atom "true"))
    (.sub (.pair (.atom "succ") (.pair (.atom "succ") (.atom "zero"))) natTy)
    (.decide (.eq (.app isTwo two) (.atom "true")))
/-- The least witness, found by search: a natural number `n` with `isTwo n = true`. -/
def findTwoD : D := .find isTwoD twoExists

/-! ## Universe polymorphism -/

def lvl0 : D := .refineIntro (.eq (.prim .le (.int 0) (.var 0)) (.atom "true")) (.int 0)
  (.decide (.eq (.prim .le (.int 0) (.int 0)) (.atom "true")))

/-- `id : Π (ℓ : level) (A : U ℓ). A → A`. -/
def idLTy : Ty := .arr lvlTy (.arr (.univL (.var 0)) (.arr (.el (.var 0)) (.el (.var 1))))
def idLD : D := .lam lvlTy (.lam (.univL (.var 0)) (.lam (.el (.var 0)) (.var 0)))
/- `id 0 nat zero : nat`. -/

/- `U ℓ : U (ℓ + 1)`. -/

/-- `List : Π (ℓ : level). U ℓ → U ℓ`. -/
def listLD : D := .lam lvlTy (.lam (.univL (.var 0)) (.codeL (quote (listTy (.var 0))) (.var 1)))

/-! ## Termination -/

/-- `half n`, recurring on the predecessor of the predecessor: its argument is smaller by
transitivity. -/
def halfD : D :=
  .fix natTy natTy
    (.case 1 (.atom "zero") (.atom "zero")
      (.tlet (.snd (.var 1) (.atom "succ") natTy)
        (.case 0 (.atom "zero") (.atom "zero")
          (.pair (.atom "succ") (.app (.var 1)
            (.refineIntro (.lt (.var 0) (.var 3)) (.snd (.var 0) (.atom "succ") natTy)
              (.ltTrans (.ltSnd (.var 0))
                (.rewrite (.symm (.ofSing (.sub (.var 0) (.sing (.snd (.var 2))))))
                  (.ltSnd (.var 2)) (.lt (.var 0) (.var 3)))))))
          natTy.shift))
      natTy.shift)


/-- The predicate of a refinement type. -/
def refinePred : Ty → Ty
  | .ex _ (.and _ P) => P
  | T => T

/-- Tail-recursive addition, `addAcc (n, k) = case n of zero -> k; _ -> addAcc (n - 1, k + 1)`:
its argument does not shrink, but its first component does. -/
def natPair : Ty := .prod natTy natTy
def fstTm : Tm := lam (.fst (.var 0))
def fstD : D := .lam natPair (.fst (.var 0) natTy natTy)
def addAccArg : D :=
  .pair (.snd (.var 0) (.atom "succ") natTy) (.pair (.atom "succ") (.snd (.var 2) natTy natTy))
def addAccArgTm : Tm := .pair (.snd (.var 0)) (.pair (.atom "succ") (.snd (.var 2)))
def addAccP : Ty := refinePred ((natPair.shift.refine (lexBelow fstTm fstTm)).shift.shift)
def addAccD : D :=
  .fixM natPair natTy fstD fstD
    (.tlet (.fst (.var 1) natTy natTy)
      (.case 0 (.atom "zero")
        (.snd (.var 2) natTy natTy)
        (.app (.var 1)
          (.refineIntro addAccP addAccArg
            (.sub
              (.rewrite (.symm (.conv (.app fstD (.var 2)) (.fst (.var 2))))
                (.rewrite (.symm (.conv (.app fstD addAccArg) (.snd (.var 0))))
                  (.rewrite (.ofSing (.sub (.var 0) (.sing (.fst (.var 2)))))
                    (.ltSnd (.var 0)) (.lt (.snd (.var 1)) (.var 0)))
                  (.lt (.var 0) (.fst (.var 3))))
                (.lt (Tm.app fstTm addAccArgTm).shift (.var 0)))
              (addAccP.inst addAccArgTm))))
        natTy))


/-! ## Extensional equality -/

/-- Two different functions that agree on every argument: `fun x -> {x, ok}` and
`fun x -> case x of _ -> {x, ok}`. They are not equal (closures are compared by their code), but
they are extensionally equal, by function extensionality. -/
def fTm : Tm := lam (.pair (.var 0) ok)
def gTm : Tm := lam (.case (.var 0) .any (.pair (.var 0) ok) (.atom "no"))
def fD : D := .lam .any (.pair (.var 0) (.atom "ok"))
def gD : D := .lam .any (.case 0 .any (.pair (.var 0) (.atom "ok")) (.absurd 0 (.atom "no") (.prod .any (.atom "ok"))) (.prod .any (.atom "ok")))
def funextD : D :=
  .funext fD gD (.allIntro .any (.extOfEq (.conv (.app fD (.var 0)) (.app gTm (.var 0)))))

/-- Eta: `not` is extensionally `fun b -> not b`. -/
def etaNotD : D := .etaFun notD

/-- A coercion along a proven inclusion, which the subtyping algorithm cannot see:
`Π (A B : U₀). (∀ x : A. x ∈ B) → A → B`. -/
def subsetTy : Ty := .all (.el (.var 1)) (Ty.mem (.var 0) (.el (.var 1)))
def castTy : Ty := .arr (.univ 0) (.arr (.univ 0) (.arr subsetTy (.arr (.el (.var 2)) (.el (.var 2)))))
def castD : D :=
  .lam (.univ 0) (.lam (.univ 0) (.lam subsetTy (.lam (.el (.var 2)) (.ofMem (.allElim (.var 1) (.var 0))))))

/-- Rewriting under a binder: `∀ f g : any → any. f = g → (fun x -> f x) = (fun x -> g x)`. The
rewritten variable occurs inside the body of a function, which only extensional equality allows. -/
def totalFn : Ty := .arr .any .any
def lamApp (f : Nat) : Tm := lam (.app (.var (f + 1)) (.var 0))
def congLamTy : Ty := .all totalFn (.all totalFn (.all (.eq (.var 1) (.var 0)) (.eq (lamApp 2) (lamApp 1))))
def congLamD : D :=
  .allIntro totalFn (.allIntro totalFn (.allIntro (.eq (.var 1) (.var 0))
    (.rewrite (.var 0) (.refl (.lam .any (.app (.var 3) (.var 0))))
      (.eq (lam (.app (.var 4) (.var 0))) (lam (.app (.var 1) (.var 0)))))))

/-! ## Checking in the Lean kernel -/

theorem unpack_ok : check [] unpackD (.arr pointedTy (.el (.fst (.var 0)))) = true := by decide
theorem contra_ok : check [] contraD contraTy = true := by decide
theorem decide_ok : check [] (.decide (.eq (.prim .add (.int 2) (.int 3)) (.int 5)))
    (.eq (.prim .add (.int 2) (.int 3)) (.int 5)) = true := by decide
theorem ltSucc_ok : check [] ltSuccD ltSuccTy = true := by decide
theorem leMax_ok : check [] leMaxD leMaxTy = true := by decide
theorem inst_ok : check [] instD instTy = true := by decide
theorem twoEven_ok : check [] twoEvenD evenTy = true := by decide
theorem evenNat_ok : check [] evenNatD (.arr evenTy natTy) = true := by decide
theorem lengthEO_ok : check [] lengthEO (.and (.arr evenL evenN) (.arr oddL oddN)) = true := by decide
theorem polyId_ok : check [] polyIdD (.allT (.arr (.tvar 0) (.tvar 0))) = true := by decide
theorem polyIdNat_ok : check [] (.allTElim polyIdD natTy) (.arr natTy natTy) = true := by decide
theorem leibniz_ok : check [] leibnizD leibnizTy = true := by decide
theorem findTwo_ok :
    check [] findTwoD (natTy.refine (.eq (.app isTwo.shift (.var 0)) (.atom "true"))) = true := by decide
theorem findTwo_val : check [] (.decide (.eq (findTm isTwo) two)) (.eq (findTm isTwo) two) = true := by decide
theorem idL_ok : check [] idLD idLTy = true := by decide
theorem idLNat_ok :
    check [] (.unfoldEl (.app (.app (.app idLD lvl0) (.code natC 0)) (.foldEl (.atom "zero") natC))) natTy = true := by
  decide
theorem univSucc_ok :
    check [] (.lam lvlTy (.codeUnivV (.var 0))) (.arr lvlTy (.univL (.prim .add (.var 0) (.int 1)))) = true := by decide
theorem listL_ok : check [] listLD (.arr lvlTy (.arr (.univL (.var 0)) (.univL (.var 1)))) = true := by decide
theorem half_ok : check [] halfD (.arr natTy natTy) = true := by decide
theorem addAcc_ok : check [] addAccD (.arr natPair natTy) = true := by decide
theorem funext_ok : check [] funextD (.ext fTm gTm) = true := by decide
/-- Equality is extensional: the two different functions are equal. -/
theorem fg_eq : check [] (.eqOfExt funextD) (.eq fTm gTm) = true := by decide
/-- Eta is an equation. -/
theorem etaNot_eq : check [] (.eqOfExt etaNotD) (.eq notTm (lam (.app notTm (.var 0)))) = true := by decide
theorem congLam_ok : check [] congLamD congLamTy = true := by decide
theorem etaNot_ok : check [] etaNotD (.ext notTm (lam (.app notTm (.var 0)))) = true := by decide
theorem cast_ok : check [] castD castTy = true := by decide

end SetTT.Examples
