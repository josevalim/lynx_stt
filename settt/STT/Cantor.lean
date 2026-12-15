import STT.ProvLib
import STT.Parity

/-!
# Cantor's theorem, in the calculus

No function from a set `x` onto its subsets. Functions are graphs: sets of (native) pairs. The
proof is the diagonal argument, written in `Prov` and so checkable by the kernel (`cantor_checks`).

Statement, with `(a, s) ∈ f` for `‖({a} × {s}) ∩ el f‖`:

  `⋂ x : V. ⋂ f : sets. ¬(Fun f x ∧ Onto f x)`

where `Fun f x` says every `a ∈ x` is related to at most one set, and `Onto f x` says every
subset of `x` is related to some `a ∈ x`.
-/

namespace STT
namespace Cantor

/-- Facts given as a conjunction of derivations. -/
def Facts (Γ : Ctx) : List (Ty × Ty) → Prop
  | [] => True
  | f :: l => Prov Γ f.1 f.2 ∧ Facts Γ l

theorem Facts.mem {Γ : Ctx} : ∀ {l : List (Ty × Ty)}, Facts Γ l → ∀ f ∈ l, Prov Γ f.1 f.2
  | [], _, _, h => nomatch h
  | _ :: _, ⟨h₁, h₂⟩, _, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h₁
    · exact Facts.mem h₂ _ hm

/-- A propositional step, checked by truth tables. -/
theorem byFacts {Γ : Ctx} {A B : Ty} (Φ : List (Ty × Ty)) (hΦ : Facts Γ Φ)
    (h : tautCheck Φ A B = true) : Prov Γ A B :=
  Prov.taut Φ hΦ.mem ((tautCheck_iff _ _ _).1 h)

def imp (P Q : Ty) : Ty := .or (.not P) Q

/-- `(a, s) ∈ f`. -/
def pin (a s f : Nat) : Ty := Ty.ne (.and (.prod (.sing a) (.sing s)) (.el f))

/-- With `f = 0, x = 1`: each `a ∈ x` is related to at most one set. -/
def Fun : Ty := Ty.all (.el 1) (Ty.all .V (Ty.all .V (imp (.and (pin 2 1 3) (pin 2 0 3)) (eqP 1 0))))

/-- With `f = 0, x = 1`: every subset of `x` is related to some `a ∈ x`. -/
def Onto : Ty := Ty.all .V (imp (Ty.le (.el 0) (.el 2)) (Ty.ne (.big (.el 2) (pin 0 1 2))))

def statement : Ty := Ty.all .V (Ty.all .sets (.not (.and Fun Onto)))

/-- The diagonal, with `h = 0, f = 1, x = 2`: the members `a` not in the set related to them. -/
def T : Ty := .not (.big .V (.and (.el 0) (.big .any (.and (.sing 0) (pin 0 1 3)))))

/-- `d` (variable 0) is the diagonal subset of `x`. -/
def E : Ty := Ty.eqSet (.el 0) (.and (.el 3) T.shift)

/-- The body of the diagonal's complement, under `s`. -/
def B (f : Nat) : Ty := .and (.el 0) (.big .any (.and (.sing 0) (pin 0 1 (f + 2))))

/-! Contexts, innermost first. -/
abbrev Γ₁ : Ctx := [.sets, .V]
abbrev Γ₂ : Ctx := .and Fun Onto :: Γ₁
abbrev Γ₃ : Ctx := .V :: Γ₂
abbrev Γ₄ : Ctx := E :: Γ₃
abbrev Γ₅ : Ctx := .el 4 :: Γ₄
abbrev Γ₆ : Ctx := pin 0 2 4 :: Γ₅

/-! In `Γ₄`: `e = 0, d = 1, h = 2, f = 3, x = 4`. -/

theorem d_sub : Prov Γ₄ (.el 1) (.and (.el 4) T.shift.shift) :=
  Prov.leE (byFacts [(.any, E.shift)] ⟨Prov.hyp 0 rfl, trivial⟩ (by decide +kernel))

theorem sub_d : Prov Γ₄ (.and (.el 4) T.shift.shift) (.el 1) :=
  Prov.leE (byFacts [(.any, E.shift)] ⟨Prov.hyp 0 rfl, trivial⟩ (by decide +kernel))

/-- Some `a ∈ x` is related to `d`. -/
theorem onto_d : Prov Γ₄ .any (Ty.ne (.big (.el 4) (pin 0 2 4))) := by
  have hO : Prov Γ₄ .any (Ty.all .V (imp (Ty.le (.el 0) (.el 5)) (Ty.ne (.big (.el 5) (pin 0 1 5))))) :=
    byFacts [(.any, (Ty.and Fun Onto).rename (· + 3))] ⟨Prov.hyp 2 rfl, trivial⟩ (by decide +kernel)
  have hd := Prov.allE hO (Prov.lookup 1 : Prov Γ₄ (.sing 1) .V)
  have hle : Prov Γ₄ .any (Ty.le (.el 1) (.el 4)) := Prov.leI (Prov.trans d_sub (Prov.alg (by decide +kernel)))
  exact byFacts [(.any, _), (.any, _)] ⟨hd, hle, trivial⟩ (by decide +kernel)

/-! In `Γ₆`: `m = 0` (`(a, d) ∈ f`), `a = 1, e = 2, d = 3, h = 4, f = 5, x = 6`. -/

/-- If `a ∈ d`, then `a ∉ d`. -/
theorem case_in : Prov Γ₆ (Ty.mem 1 (.el 3)) .empty := by
  apply Prov.underHyp
  -- `i = 0, m = 1, a = 2, e = 3, d = 4, h = 5, f = 6, x = 7`
  have had : Prov (Ty.mem 1 (.el 3) :: Γ₆) (.sing 2) (.el 4) := Prov.memE (Prov.hyp 0 rfl)
  have hsub : Prov (Ty.mem 1 (.el 3) :: Γ₆) (.el 4) (.and (.el 7) (T.rename (· + 5))) :=
    Prov.weaken _ (Prov.weaken _ (Prov.weaken _ d_sub))
  have hm : Prov (Ty.mem 1 (.el 3) :: Γ₆) .any (pin 2 4 6) := Prov.hyp 1 rfl
  have hin : Prov (Ty.mem 1 (.el 3) :: Γ₆) (.sing 2)
      (.and (.sing 2) (pin 2 4 6)) := byFacts [(.any, _)] ⟨hm, trivial⟩ (by decide +kernel)
  have h₁ : Prov (Ty.mem 1 (.el 3) :: Γ₆) (.sing 2) (.big .any (.and (.sing 0) (pin 0 5 7))) :=
    Prov.trans hin (Prov.bigIntro (B := .and (.sing 0) (pin 0 5 7)) 2 (Prov.alg (by decide +kernel)))
  have h₂ : Prov (Ty.mem 1 (.el 3) :: Γ₆) (.sing 2) (.big .V (B 6)) :=
    Prov.trans (byFacts [(_, _), (_, _)] ⟨had, h₁, trivial⟩ (by decide +kernel))
      (Prov.bigIntro (B := B 6) 4 (Prov.lookup 4))
  have h₃ : Prov (Ty.mem 1 (.el 3) :: Γ₆) (.sing 2) .empty :=
    byFacts [(_, _), (_, _), (_, _)] ⟨had, hsub, h₂, trivial⟩ (by decide +kernel)
  exact Prov.absurd _ _ h₃

/-! In `Γ₈ = s :: n :: Γ₆`: `s = 0, n = 1` (`a ∉ d`), `m = 2, a = 3, e = 4, d = 5, h = 6, f = 7, x = 8`. -/
abbrev Γ₇ : Ctx := .not (Ty.mem 1 (.el 3)) :: Γ₆
abbrev Γ₈ : Ctx := .V :: Γ₇

/-- If `a` is in `s` and related to `s`, then `s = d`, so `a ∈ d`. -/
theorem related_s : Prov Γ₈ (.and (.sing 3) (.big .any (.and (.sing 0) (pin 0 1 8)))) (pin 3 0 7) := by
  refine Prov.trans (Prov.distrib _ _ _) (Prov.bigElim ?_)
  -- `a' = 0, s = 1, a = 4, f = 8`
  have heq : Prov (.any :: Γ₈) (.and (.sing 4) (.and (.sing 0) (pin 0 1 8))) (eqP 0 4) :=
    Prov.trans (Prov.alg (B := .and (.sing 0) (.sing 4)) (by decide +kernel)) (Prov.neSelf _)
  have hrw : Prov (.any :: Γ₈) (eqP 0 4) (imp (pin 0 1 8) (pin 4 1 8)) := by
    apply Prov.underHyp
    have h := Prov.rewrite (B := pin 0 3 10) (Prov.singOfEq (Prov.hyp 0 rfl :
      Prov (eqP 0 4 :: .any :: Γ₈) .any (eqP 1 5)))
    exact byFacts [(_, _)] ⟨h, trivial⟩ (by decide +kernel)
  exact byFacts [(_, _), (_, _)] ⟨heq, hrw, trivial⟩ (by decide +kernel)

theorem s_is_d : Prov Γ₈ (eqP 5 0) (imp (Ty.mem 3 (.el 0)) (Ty.mem 3 (.el 5))) := by
  apply Prov.underHyp
  have h₁ : Prov (eqP 5 0 :: Γ₈) .any (eqP 6 1) := Prov.hyp 0 rfl
  have h₂ : Prov (eqP 5 0 :: Γ₈) .any (eqP 1 6) :=
    Prov.trans h₁ (Prov.neMono (Prov.alg (by decide +kernel)))
  have h := Prov.rewrite (B := Ty.mem 5 (.el 0)) (Prov.singOfEq h₂)
  exact byFacts [(_, _)] ⟨h, trivial⟩ (by decide +kernel)

/-- If `a ∉ d`, then `a ∈ d`. -/
theorem case_out : Prov Γ₆ (.not (Ty.mem 1 (.el 3))) .empty := by
  apply Prov.underHyp
  -- `n = 0, m = 1, a = 2, e = 3, d = 4, h = 5, f = 6, x = 7`
  have hn : Prov Γ₇ .any (.not (Ty.mem 2 (.el 4))) := Prov.hyp 0 rfl
  have hself : Prov Γ₇ (.and (.sing 2) (.el 4)) (Ty.mem 2 (.el 4)) := Prov.neSelf _
  have hax : Prov Γ₇ (.sing 2) (.el 7) := Prov.lookup 2
  have hsup : Prov Γ₇ (.and (.el 7) (T.rename (· + 5))) (.el 4) :=
    Prov.weaken _ (Prov.weaken _ (Prov.weaken _ sub_d))
  have hnT : Prov Γ₇ (.sing 2) (.big .V (B 6)) :=
    byFacts [(_, _), (_, _), (_, _), (_, _)] ⟨hn, hself, hax, hsup, trivial⟩ (by decide +kernel)
  have hbody : Prov Γ₇ (.and (.sing 2) (.big .V (B 6))) .empty := by
    refine Prov.trans (Prov.distrib _ _ _) (Prov.bigElim ?_)
    have hFun : Prov Γ₈ .any (Ty.all (.el 8) (Ty.all .V (Ty.all .V
        (imp (.and (pin 2 1 10) (pin 2 0 10)) (eqP 1 0))))) :=
      byFacts [(.any, (Ty.and Fun Onto).rename (· + 7))] ⟨Prov.hyp 6 rfl, trivial⟩ (by decide +kernel)
    have hF := Prov.allE hFun (Prov.lookup 3 : Prov Γ₈ (.sing 3) (.el 8))
    have hF₁ := Prov.allE hF (Prov.lookup 5 : Prov Γ₈ (.sing 5) .V)
    have hF₂ := Prov.allE hF₁ (Prov.lookup 0 : Prov Γ₈ (.sing 0) .V)
    have hm : Prov Γ₈ .any (pin 3 5 7) := Prov.hyp 2 rfl
    have hn' : Prov Γ₈ .any (.not (Ty.mem 3 (.el 5))) := Prov.hyp 1 rfl
    have hself' : Prov Γ₈ (.and (.sing 3) (.el 0)) (Ty.mem 3 (.el 0)) := Prov.neSelf _
    exact byFacts [(_, _), (_, _), (_, _), (_, _), (_, _), (_, _)]
      ⟨related_s, hself', hF₂, hm, s_is_d, hn', trivial⟩ (by decide +kernel)
  exact Prov.absurd (x := 2) _ _ (Prov.trans (byFacts [(_, _)] ⟨hnT, trivial⟩ (by decide +kernel)) hbody)

theorem in_d_or_not : Prov Γ₆ .any .empty :=
  byFacts [(_, _), (_, _)] ⟨case_in, case_out, trivial⟩ (by decide +kernel)

theorem no_diag_preimage : Prov Γ₄ .any .empty := by
  have h : Prov Γ₄ (.big (.el 4) (pin 0 2 4)) .empty := Prov.bigElim (Prov.underHyp in_d_or_not)
  exact Prov.trans onto_d (Prov.trans (Prov.neMono h)
    (Prov.bigElim (Prov.absurd (x := 0) _ _ (Prov.lookup 0))))

/-- **Cantor's theorem.** -/
theorem cantor : Prov [] .any statement := by
  have hsep : Prov Γ₂ .any (.big .V E) := Prov.sep (x := 2) T (Prov.lookup 2)
  have h₂ : Prov Γ₂ .any .empty :=
    Prov.trans hsep (Prov.bigElim (Prov.underHyp no_diag_preimage))
  have h₁ : Prov Γ₁ (.and Fun Onto) .empty := Prov.underHyp h₂
  exact Prov.allI (Prov.allI (byFacts [(_, _)] ⟨h₁, trivial⟩ (by decide +kernel)))

/-- The kernel accepts a derivation of Cantor's theorem. -/
theorem cantor_checks : ∃ d : Deriv, d.check [] [] (.sub .any statement) = true :=
  Prov.checkable cantor

end Cantor
end STT
