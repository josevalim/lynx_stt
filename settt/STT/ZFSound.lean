import STT.ZF

/-!
# ZFC is derivable in the core

Each axiom of ZFC has a derivation from the rules for sets, and the structural rules of natural
deduction are the derived rules of `ProvLib`. The set-existence axioms (separation, pairing,
union, power set, replacement) share one argument, `exSetOf`: a rule gives a set whose members
are a type `T`, and `T` is the refinement `{z ∈ V | ψ z}` of the axiom's formula.
-/

namespace STT.ZF
open Prov TST

variable {Γ : Ctx}

/-! ## Helpers -/

theorem V_sets : Prov Γ .V .sets :=
  Prov.trans (Prov.unfold Ty.V_pol)
    (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0)))

theorem lookupV {Δ x : Nat} (hx : x < Δ) : Prov (ctxOf Δ) (.sing x) .V := by
  have := Prov.lookup (Γ := ctxOf Δ) x; rw [lookup_ctxOf Δ x hx] at this; exact this

/-- Instantiate a `∀` over pure sets at a variable. -/
theorem allTrE {X : Ty} {φ : Fm} {w : Nat} (h : Prov Γ X (Fm.all φ).tr) (hw : Prov Γ (.sing w) .V) :
    Prov Γ X (φ.inst w).tr := by
  rw [Fm.inst, Fm.tr_rename]; exact Prov.allE h hw

/-- `∃` from a witness variable. -/
theorem exTrI {φ : Fm} {w : Nat} (hw : Prov Γ (.sing w) .V) (h : Prov Γ .any (φ.inst w).tr) :
    Prov Γ .any (Fm.ex φ).tr := by
  rw [Fm.inst, Fm.tr_rename] at h
  exact exTr (Prov.trans h (bigIntro w hw))

/-- `∃` elimination: continue with a fresh witness and its property. -/
theorem exTrElim {φ : Fm} {X C : Ty} (h : Prov Γ X (Fm.ex φ).tr) (k : Prov (Ty.V :: Γ) φ.tr C.shift) :
    Prov Γ X C :=
  Prov.trans (exTrE h) (bigElim k)

/-- Inclusion as a proposition is monotone. -/
theorem leMono {A A' B B' : Ty} (hA : Prov Γ A' A) (hB : Prov Γ B B') : Prov Γ (A.le B) (A'.le B') := by
  refine underHyp ?_
  have h := leE (hyp0 (Γ := Γ) (X := A.le B) rfl)
  exact leI (Prov.trans (weaken _ hA) (Prov.trans h (weaken _ hB)))

theorem eqSetMono {E A A' : Ty} (h₁ : Prov Γ A A') (h₂ : Prov Γ A' A) :
    Prov Γ (Ty.eqSet E A) (Ty.eqSet E A') := by
  have l₁ := leMono (refl E) h₁
  have l₂ := leMono h₂ (refl E)
  exact byTaut2 l₁ l₂ fun v f₁ f₂ h => by
    simp only [Ty.eqSet, Ty.pv_and] at h ⊢; exact ⟨f₁ h.1, f₂ h.2⟩

/-! ## Set existence -/

/-- The refinement `{z ∈ V | ψ z}`, moved under `k` binders. -/
def Rf (ψ : Fm) (k : Nat) : Ty := .big .V (.and (.sing 0) (ψ.tr.rename (Ty.up (· + k))))

theorem Rf_shift (ψ : Fm) (k : Nat) : (Rf ψ k).shift = Rf ψ (k + 1) := by
  simp only [Rf, Ty.shift, Ty.rename, Ty.and, Ty.V_rename, Ty.rename_rename, Ty.up_comp]
  rfl

theorem Rf_zero (ψ : Fm) : Rf ψ 0 = .big .V (.and (.sing 0) ψ.tr) := by
  simp only [Rf]
  have : Ty.up (· + 0) = id := by funext i; cases i <;> rfl
  rw [this, Ty.rename_id]

theorem Rf_V (ψ : Fm) (k : Nat) : Prov Γ (Rf ψ k) .V :=
  bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0))

private theorem setOf_dir (ψ : Fm)
    (h₁ : Prov (Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) (.el 1) (Rf ψ 2))
    (h₂ : Prov (Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) (Rf ψ 2) (.el 1)) :
    Prov (Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) .any (Fm.all (.iff (.mem 0 2) (ψ.rename (Ty.up (· + 2))))).tr := by
  refine allI (iffTr ?_ ?_)
  · refine underHyp ?_
    have hz : Prov ((Fm.mem 0 2).tr :: .V :: Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) (.sing 1) (.el 3) :=
      memE (Prov.hyp (Γ := (Fm.mem 0 2).tr :: .V :: Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) 0 rfl)
    have h₁' := weaken (Fm.mem 0 2).tr (weaken .V h₁)
    rw [Rf_shift, Rf_shift] at h₁'
    have hu := unpack (A := .V) (P := ψ.tr.rename (Ty.up (· + 4)))
      (by rw [TST.Ty.isProp_rename]; exact Fm.tr_isProp _) (Prov.trans hz h₁')
    have e : (ψ.tr.rename (Ty.up (· + 4))).inst 1 = (Fm.rename (Ty.up (· + 2)) ψ).tr.shift := by
      simp only [Ty.inst, Ty.shift, ← Fm.tr_rename, Fm.rename_rename]
      congr 2; funext i; cases i <;> rfl
    rw [e] at hu; exact hu
  · refine underHyp ?_
    let Γ₄ := (Fm.rename (Ty.up (· + 2)) ψ).tr :: Ty.V :: Ty.eqSet (.el 0) (Rf ψ 1) :: Ty.V :: Γ
    have hφ := Prov.hyp (Γ := Γ₄) 0 (by simp only [Γ₄, STT.lookup, Ty.shift, TST.Ty.isProp_rename]; exact Fm.tr_isProp _)
    have hi := bigIntro (Γ := Γ₄) (B := Ty.and (.sing 0) (ψ.tr.rename (Ty.up (· + 4)))) 1 (Prov.lookup 1)
    have e : (ψ.tr.rename (Ty.up (· + 4))).inst 1 = STT.lookup Γ₄ 0 := by
      simp only [Γ₄, STT.lookup, Ty.inst, Ty.shift, ← Fm.tr_rename, Fm.rename_rename]
      congr 2; funext i; cases i <;> rfl
    have hT : Prov Γ₄ (.sing 1) (Rf ψ 4) :=
      Prov.trans (byTaut1 hφ fun v f h => (Ty.pv_and v _ _).2 ⟨h, by
        show Ty.pv v ((ψ.tr.rename (Ty.up (· + 4))).inst 1)
        rw [e]; exact f ((Ty.pv_any v).2 trivial)⟩) hi
    have h₂' := weaken (Fm.rename (Ty.up (· + 2)) ψ).tr (weaken .V h₂)
    rw [Rf_shift, Rf_shift] at h₂'
    exact memI (Prov.trans hT h₂')

/-- **Set existence.** A set whose members are `T`, with `T` the refinement of `ψ`, gives
`∃ s. ∀ z. z ∈ s ↔ ψ z`. -/
theorem exSetOf {T : Ty} {ψ : Fm} (hS : Prov Γ .any (.big .V (.eqSet (.el 0) T.shift)))
    (h₁ : Prov Γ T (Rf ψ 0)) (h₂ : Prov Γ (Rf ψ 0) T) :
    Prov Γ .any (Fm.ex (.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ))))).tr := by
  have hS' : Prov Γ .any (.big .V (.eqSet (.el 0) (Rf ψ 1))) := by
    refine Prov.trans hS (bigMono (refl _) (eqSetMono ?_ ?_))
    · have := weaken Ty.V h₁; rw [Rf_shift] at this; exact this
    · have := weaken Ty.V h₂; rw [Rf_shift] at this; exact this
  refine exTr (Prov.trans hS' (bigElim (underHyp ?_)))
  have hX := Prov.hyp (Γ := Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) 0 rfl
  have e : STT.lookup (Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) 0 =
      Ty.eqSet (.el 1) (Rf ψ 1).shift := rfl
  rw [e, Rf_shift] at hX
  have h₁ := leE (andE₁ hX)
  have h₂ := leE (andE₂ hX)
  have hs : Prov (Ty.eqSet (.el 0) (Rf ψ 1) :: .V :: Γ) (.sing 1) .V := Prov.lookup 1
  have e₁ : (Ty.big .V (Fm.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ)))).tr).shift.shift =
      .big .V ((Fm.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ)))).rename (Ty.up (· + 2))).tr := by
    simp only [Ty.shift, Ty.rename, Ty.V_rename, ← Fm.tr_rename, Fm.rename_rename, Ty.up_comp]
    rfl
  rw [e₁]
  refine Prov.trans ?_ (bigIntro 1 hs)
  have e₂ : (((Fm.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ)))).rename (Ty.up (· + 2))).tr).inst 1 =
      (Fm.all (.iff (.mem 0 2) (ψ.rename (Ty.up (· + 2))))).tr := by
    rw [Ty.inst, ← Fm.tr_rename, Fm.rename_rename]
    simp only [Fm.rename, Fm.iff, Fm.and, Fm.neg, Fm.rename_rename, Ty.up_comp]
    rfl
  rw [e₂]
  exact setOf_dir ψ h₁ h₂

/-! ## Extensionality -/

private abbrev extCtx (Γ : Ctx) : Ctx := (Fm.all (.iff (.mem 0 2) (.mem 0 1))).tr :: .V :: .V :: Γ

private theorem extSub (a b : Nat) (ha : a = 2 ∨ a = 1) (hb : b = 3 - a)
    (hX : Prov (extCtx Γ) .any (Fm.all (.iff (.mem 0 3) (.mem 0 2))).tr)
    (hl : Prov (extCtx Γ) (.sing a) .V) : Prov (extCtx Γ) (.el a) (.el b) := by
  refine Prov.trans (selfBig _) (bigElim ?_)
  have hz : Prov (Ty.el a :: extCtx Γ) (.sing 0) (.el (a + 1)) := Prov.lookup 0
  have hl' : Prov (Ty.el a :: extCtx Γ) (.sing (a + 1)) .V := weaken (Ty.el a) hl
  have hzl : Prov (Ty.el a :: extCtx Γ) (.sing 0) .V := Prov.trans hz (elV hl')
  have hX' : Prov (Ty.el a :: extCtx Γ) .any (Fm.all (.iff (.mem 0 4) (.mem 0 3))).tr := weaken (Ty.el a) hX
  have h₂ : Prov (Ty.el a :: extCtx Γ) .any (Fm.iff (.mem 0 3) (.mem 0 2)).tr := allTrE hX' hzl
  rcases ha with rfl | rfl <;> subst hb
  · exact memE (Prov.trans (memI hz) (iffTrE₁ h₂))
  · exact memE (Prov.trans (memI hz) (iffTrE₂ h₂))

theorem ext_ok : Prov Γ .any extAx.tr := by
  refine allI (allI (impTr ?_))
  have hX : Prov (extCtx Γ) .any (Fm.all (.iff (.mem 0 3) (.mem 0 2))).tr :=
    Prov.hyp (Γ := extCtx Γ) 0 rfl
  have hx : Prov (extCtx Γ) (.sing 2) .V := Prov.lookup 2
  have hy : Prov (extCtx Γ) (.sing 1) .V := Prov.lookup 1
  exact memI (extS (Prov.trans hx V_sets) (Prov.trans hy V_sets)
    (extSub 2 1 (.inl rfl) rfl hX hx) (extSub 1 2 (.inr rfl) rfl hX hy))

/-! ## Separation -/

theorem inst_up1 (A : Ty) : (A.rename (Ty.up (· + 1))).inst 0 = A := by
  have : Ty.up (· + 1) = Ty.up Nat.succ := rfl
  rw [this, Ty.inst_up_shift]

theorem sep_ok (φ : Fm) : Prov Γ .any (sepAx φ).tr := by
  refine allI ?_
  let ψ : Fm := .and (.mem 0 1) (φ.rename (Ty.up Nat.succ))
  have e : Fm.and (.mem 0 2) (φ.rename (Ty.up (· + 2))) = ψ.rename (Ty.up Nat.succ) := by
    simp only [ψ, Fm.and, Fm.neg, Fm.rename, Fm.rename_rename, Ty.up_comp]; rfl
  show Prov (.V :: Γ) .any (Fm.ex (.all (.iff (.mem 0 1) (Fm.and (.mem 0 2) (φ.rename (Ty.up (· + 2))))))).tr
  rw [e]
  let Rφ : Ty := .big .V (.and (.sing 0) (φ.tr.rename (Ty.up Nat.succ)))
  refine exSetOf (T := .and (.el 0) Rφ) (Prov.sep Rφ (Prov.lookup 0)) ?_ ?_
  · rw [Rf_zero]
    refine Prov.trans (selfBig _) (bigElim ?_)
    have fz : Prov (Ty.and (.el 0) Rφ :: .V :: Γ) (.sing 0) (.and (.el 1) Rφ.shift) := Prov.lookup 0
    have hm : Prov (Ty.and (.el 0) Rφ :: .V :: Γ) .any (Fm.mem 0 1).tr := memI (andE₁ fz)
    have hφ := unpack (A := .V) (P := (φ.tr.rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ))
      (by rw [TST.Ty.isProp_rename, TST.Ty.isProp_rename]; exact Fm.tr_isProp _) (andE₂ fz)
    rw [Ty.inst_up_shift] at hφ
    have hzV : Prov (Ty.and (.el 0) Rφ :: .V :: Γ) (.sing 0) .V :=
      Prov.trans (andE₂ fz) (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0)))
    have hi := bigIntro (B := Ty.and (.sing 0) (ψ.tr.rename (Ty.up (· + 1)))) 0 hzV
    rw [show (Ty.and (.sing 0) (ψ.tr.rename (Ty.up (· + 1)))).inst 0 = Ty.and (.sing 0) ψ.tr from by
      show Ty.and (.sing 0) ((ψ.tr.rename (Ty.up (· + 1))).inst 0) = _; rw [inst_up1]] at hi
    have hb : Prov (Ty.and (.el 0) Rφ :: .V :: Γ) (.sing 0) (.and (.sing 0) ψ.tr) :=
      byTaut2 hm hφ fun v f₁ f₂ h => (Ty.pv_and v _ _).2 ⟨h, (pv_and v (.mem 0 1) _).2
        ⟨f₁ ((Ty.pv_any v).2 trivial), by simpa [Fm.tr_rename] using f₂ ((Ty.pv_any v).2 trivial)⟩⟩
    exact Prov.trans hb hi
  · rw [Rf_zero]
    refine bigElim ?_
    have hel : Prov (Ty.V :: .V :: Γ) (Ty.and (.sing 0) (Fm.mem 0 1).tr) (.el 1) := singAtom 0 (.el 1)
    have hi := bigIntro (Γ := Ty.V :: .V :: Γ) (B := Ty.and (.sing 0) ((φ.tr.rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ))) 0 (Prov.lookup 0)
    rw [show (Ty.and (.sing 0) ((φ.tr.rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ))).inst 0 =
      Ty.and (.sing 0) (φ.tr.rename (Ty.up Nat.succ)) from by
        show Ty.and (.sing 0) (((φ.tr.rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ)).inst 0) = _
        rw [Ty.inst_up_shift]] at hi
    exact byTaut2 hel hi fun v f₁ f₂ h => by
      rw [Ty.pv_and] at h
      have hψ := (pv_and v _ _).1 h.2
      refine (Ty.pv_and v _ _).2 ⟨f₁ ((Ty.pv_and v _ _).2 ⟨h.1, hψ.1⟩), f₂ ((Ty.pv_and v _ _).2 ⟨h.1, ?_⟩)⟩
      simpa [Fm.tr_rename] using hψ.2

/-! ## Pairing, union, power set -/

/-- A proposition met by a variable that lies in some type holds. -/
theorem propIn {x : Nat} {P : Ty} (hp : P.isProp = true) (h : Prov Γ (.sing x) P) : Prov Γ .any P :=
  propOf hp h

/-- Membership of a variable in a union splits. -/
theorem memOr {w : Nat} {A B : Ty} : Prov Γ (Ty.mem w (.or A B)) (.or (Ty.mem w A) (Ty.mem w B)) := by
  refine bigElim (propOf (x := 0) rfl ?_)
  -- In the context `[v ∈ {w} ∩ (A ∪ B)]`, `v` is `w` and lies in `A` or `B`.
  have h₀ : Prov (Ty.and (.sing w) (.or A B) :: Γ) (.sing 0) (.and (.sing (w + 1)) (.or A.shift B.shift)) :=
    Prov.lookup 0
  have hw : Prov (Ty.and (.sing w) (.or A B) :: Γ) (.sing 0) (.sing (w + 1)) := andE₁ h₀
  have ha : Prov (Ty.and (.sing w) (.or A B) :: Γ) (.and (.sing 0) A.shift) (Ty.mem (w + 1) A.shift) :=
    Prov.trans (neSelf _) (neMono (A := .and (.sing 0) A.shift) (B := .and (.sing (w + 1)) A.shift)
      (byTaut1 hw fun v f h => by rw [Ty.pv_and] at h ⊢; exact ⟨f h.1, h.2⟩))
  have hb : Prov (Ty.and (.sing w) (.or A B) :: Γ) (.and (.sing 0) B.shift) (Ty.mem (w + 1) B.shift) :=
    Prov.trans (neSelf _) (neMono (A := .and (.sing 0) B.shift) (B := .and (.sing (w + 1)) B.shift)
      (byTaut1 hw fun v f h => by rw [Ty.pv_and] at h ⊢; exact ⟨f h.1, h.2⟩))
  exact byTaut3 h₀ ha hb fun v f₀ fa fb h => by
    have := f₀ h
    simp only [Ty.pv_and, Ty.pv_or] at this ⊢
    rcases this.2 with h' | h'
    · exact .inl (fa ((Ty.pv_and v _ _).2 ⟨h, h'⟩))
    · exact .inr (fb ((Ty.pv_and v _ _).2 ⟨h, h'⟩))

theorem pair_ok : Prov Γ .any pairAx.tr := by
  refine allI (allI ?_)
  let ψ : Fm := .or (.eq 0 2) (.eq 0 1)
  show Prov (.V :: .V :: Γ) .any (Fm.ex (.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ))))).tr
  refine exSetOf (T := .or (.sing 1) (.sing 0)) (pairS (Prov.lookup 1) (Prov.lookup 0)) ?_ ?_
  · rw [Rf_zero]
    have h₁ : Prov (Ty.V :: .V :: Γ) ((Ty.and (.sing 0) ψ.tr).inst 1) (.big .V (.and (.sing 0) ψ.tr)) :=
      bigIntro (B := Ty.and (.sing 0) ψ.tr) 1 (Prov.lookup (Γ := Ty.V :: .V :: Γ) 1)
    have h₀ : Prov (Ty.V :: .V :: Γ) ((Ty.and (.sing 0) ψ.tr).inst 0) (.big .V (.and (.sing 0) ψ.tr)) :=
      bigIntro (B := Ty.and (.sing 0) ψ.tr) 0 (Prov.lookup (Γ := Ty.V :: .V :: Γ) 0)
    have r₁ : Prov (Ty.V :: .V :: Γ) .any (eqP 1 1) := Prov.eqRefl 1
    have r₀ : Prov (Ty.V :: .V :: Γ) .any (eqP 0 0) := Prov.eqRefl 0
    have k₁ : Prov (Ty.V :: .V :: Γ) (.sing 1) (.and (.sing 1) (Fm.or (.eq 1 1) (.eq 1 0)).tr) :=
      byTaut1 r₁ fun v f h => (Ty.pv_and v _ _).2 ⟨h, (pv_or v _ _).2 (.inl (f ((Ty.pv_any v).2 trivial)))⟩
    have k₀ : Prov (Ty.V :: .V :: Γ) (.sing 0) (.and (.sing 0) (Fm.or (.eq 0 1) (.eq 0 0)).tr) :=
      byTaut1 r₀ fun v f h => (Ty.pv_and v _ _).2 ⟨h, (pv_or v _ _).2 (.inr (f ((Ty.pv_any v).2 trivial)))⟩
    exact byTaut2 (Prov.trans k₁ h₁) (Prov.trans k₀ h₀) fun v f₁ f₀ h => by
      rcases (Ty.pv_or v _ _).1 h with h | h
      · exact f₁ h
      · exact f₀ h
  · rw [Rf_zero]
    refine bigElim ?_
    have s₂ : Prov (Ty.V :: .V :: .V :: Γ) (.and (.sing 0) (Fm.eq 0 2).tr) (.sing 2) := singAtom 0 (.sing 2)
    have s₁ : Prov (Ty.V :: .V :: .V :: Γ) (.and (.sing 0) (Fm.eq 0 1).tr) (.sing 1) := singAtom 0 (.sing 1)
    exact byTaut2 s₂ s₁ fun v f₂ f₁ h => by
      rw [Ty.pv_and] at h
      rcases (pv_or v _ _).1 h.2 with h' | h'
      · exact (Ty.pv_or v _ _).2 (.inl (f₂ ((Ty.pv_and v _ _).2 ⟨h.1, h'⟩)))
      · exact (Ty.pv_or v _ _).2 (.inr (f₁ ((Ty.pv_and v _ _).2 ⟨h.1, h'⟩)))

theorem union_ok : Prov Γ .any unionAx.tr := by
  refine allI ?_
  let ψ : Fm := .ex (.and (.mem 0 2) (.mem 1 0))
  show Prov (.V :: Γ) .any (Fm.ex (.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ))))).tr
  refine exSetOf (T := .big (.el 0) (.el 0)) (unionS (Prov.lookup 0)) ?_ ?_
  · refine bigElim ?_
    rw [Rf_shift]
    refine Prov.trans (selfBig _) (bigElim ?_)
    rw [Rf_shift]
    -- Context [z, y, a]: z ∈ y ∈ a.
    let Γ₃ := Ty.el 0 :: Ty.el 0 :: Ty.V :: Γ
    have hy : Prov Γ₃ (.sing 1) .V := Prov.trans (Prov.lookup 1) (elV (Prov.lookup 2))
    have hz : Prov Γ₃ (.sing 0) .V := Prov.trans (Prov.lookup 0) (elV hy)
    have hψ : Prov Γ₃ .any (Fm.ex (.and (.mem 0 3) (.mem 1 0))).tr :=
      exTrI (w := 1) hy (andTr (memI (Prov.lookup 1)) (memI (Prov.lookup 0)))
    have hi : Prov Γ₃ ((Ty.and (.sing 0) (ψ.tr.rename (Ty.up (· + 2)))).inst 0) (Rf ψ 2) :=
      bigIntro (B := Ty.and (.sing 0) (ψ.tr.rename (Ty.up (· + 2)))) 0 hz
    exact Prov.trans (byTaut1 hψ fun v f h => (Ty.pv_and v _ _).2 ⟨h, f ((Ty.pv_any v).2 trivial)⟩) hi
  · rw [Rf_zero]
    refine bigElim ?_
    -- Context [z, a]: from `∃ y. y ∈ a ∧ z ∈ y`.
    let φ : Fm := .and (.mem 0 2) (.mem 1 0)
    have hl : Prov (Ty.V :: .V :: .V :: Γ) φ.tr ((Ty.sing 1).le (.big (.el 2) (.el 0))) := by
      refine underHyp ?_
      have hφ : Prov (φ.tr :: .V :: .V :: .V :: Γ) .any (Fm.and (.mem 1 3) (.mem 2 1)).tr := hyp0 (Fm.tr_isProp _)
      have hya := memE (andTrE₁ hφ)
      have hzy := memE (andTrE₂ hφ)
      have hi : Prov (φ.tr :: .V :: .V :: .V :: Γ) ((Ty.el 0).inst 1) (.big (.el 3) (.el 0)) :=
        bigIntro (B := .el 0) 1 hya
      exact leI (Prov.trans hzy hi)
    have hx : Prov (Ty.V :: .V :: Γ) (.and (.sing 0) ψ.tr) (.big .V (.and (Ty.sing 0).shift φ.tr)) :=
      Prov.trans (byTaut1 (exTrE (φ := φ) (refl ψ.tr)) fun v f h => by
        rw [Ty.pv_and] at h ⊢; exact ⟨h.1, f h.2⟩) (distrib _ _ _)
    refine Prov.trans hx (bigElim ?_)
    have := neSelf (Γ := Ty.V :: .V :: .V :: Γ) (Ty.diff (.sing 1) (.big (.el 2) (.el 0)))
    exact byTaut2 hl this fun v f₁ f₂ h => by
      rw [Ty.pv_and] at h
      have hl' : ¬(Ty.diff (.sing 1) (.big (.el 2) (.el 0))).ne.pv v := f₁ h.2
      exact Classical.byContradiction fun hn => hl' (f₂ ((Ty.pv_and v _ _).2 ⟨h.1, hn⟩))

theorem power_ok : Prov Γ .any powerAx.tr := by
  refine allI ?_
  let ψ : Fm := .all (.imp (.mem 0 1) (.mem 0 2))
  show Prov (.V :: Γ) .any (Fm.ex (.all (.iff (.mem 0 1) (ψ.rename (Ty.up Nat.succ))))).tr
  refine exSetOf (T := .big .V (.and (.sing 0) (.le (.el 0) (.el 1)))) (powerS (Prov.lookup 0)) ?_ ?_
  · rw [Rf_zero]
    refine bigMono (refl _) ?_
    have hle : Prov (Ty.V :: .V :: Γ) (Ty.le (.el 0) (.el 1)) ψ.tr := by
      refine allI (underHyp ?_)
      have hs : Prov (Ty.le (.el 1) (.el 2) :: .V :: .V :: .V :: Γ) (.el 2) (.el 3) := leE (hyp0 rfl)
      show Prov _ .any (Fm.imp (.mem 1 2) (.mem 1 3)).tr
      refine impTr ?_
      have hw : Prov ((Fm.mem 1 2).tr :: Ty.le (.el 1) (.el 2) :: .V :: .V :: .V :: Γ) (.sing 2) (.el 3) :=
        memE (hyp0 rfl)
      exact memI (Prov.trans hw (weaken _ hs))
    exact byTaut1 hle fun v f h => by rw [Ty.pv_and] at h ⊢; exact ⟨h.1, f h.2⟩
  · rw [Rf_zero]
    refine bigMono (refl _) ?_
    have hle : Prov (Ty.V :: .V :: Γ) ψ.tr (Ty.le (.el 0) (.el 1)) := by
      refine underHyp ?_
      show Prov _ .any (Ty.le (.el 1) (.el 2))
      refine leI (Prov.trans (selfBig _) (bigElim ?_))
      let Γ₄ := Ty.el 1 :: ψ.tr :: Ty.V :: .V :: Γ
      have hw : Prov Γ₄ (.sing 0) (.el 2) := Prov.lookup 0
      have hwV : Prov Γ₄ (.sing 0) .V := Prov.trans hw (elV (Prov.lookup 2))
      have hψ : Prov Γ₄ .any (Fm.all (.imp (.mem 0 3) (.mem 0 4))).tr := weaken _ (hyp0 (Fm.tr_isProp _))
      have hi : Prov Γ₄ (Fm.mem 0 2).tr (Fm.mem 0 3).tr := impTrE (allTrE hψ hwV)
      exact memE (Prov.trans (memI hw) hi)
    exact byTaut1 hle fun v f h => by rw [Ty.pv_and] at h ⊢; exact ⟨h.1, f h.2⟩

/-! ## Foundation -/

theorem negTr {φ : Fm} (h : Prov Γ φ.tr .empty) : Prov Γ .any (Fm.neg φ).tr :=
  byTaut1 h fun v f _ => (pv_neg v φ).2 f

theorem found_ok : Prov Γ .any foundAx.tr := by
  refine allI (impTr ?_)
  let Γ₂ := (Fm.ex (.mem 0 1)).tr :: Ty.V :: Γ
  show Prov Γ₂ .any (Fm.ex (.and (.mem 0 2) (.neg (.ex (.and (.mem 0 1) (.mem 0 3)))))).tr
  have hf := foundS (Γ := Γ₂) (x := 1) (Prov.lookup 1)
  -- If `x` is empty, the hypothesis `∃ z. z ∈ x` is contradicted.
  have c₁ : Prov Γ₂ ((Ty.el 1).le .empty) .empty := by
    refine underHyp ?_
    have hk : Prov (((Ty.el 1).le .empty) :: Γ₂) (.el 2) .empty := leE (hyp0 rfl)
    have hh : Prov (((Ty.el 1).le .empty) :: Γ₂) .any (Fm.ex (.mem 0 3)).tr :=
      weaken _ (hyp0 (Fm.tr_isProp _))
    refine exTrElim hh ?_
    exact memEmpty (B := .any) (anyLe _) (byTaut1 (weaken Ty.V hk) fun v f h => f ((Ty.pv_and v _ _).1 h).2)
  -- Otherwise a minimal member is a witness.
  let M : Ty := .big .V (.and (.sing 0) (.le (.and (.el 0) (.el 2)) .empty))
  have c₂ : Prov Γ₂ (Ty.ne (.and (.el 1) M))
      (Fm.ex (.and (.mem 0 2) (.neg (.ex (.and (.mem 0 1) (.mem 0 3)))))).tr := by
    refine bigElim ?_
    let Γ₃ := Ty.and (.el 1) M :: Γ₂
    have hy : Prov Γ₃ (.sing 0) (.and (.el 2) M.shift) := Prov.lookup 0
    have hyV : Prov Γ₃ (.sing 0) .V :=
      Prov.trans (andE₂ hy) (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0)))
    have hd := unpack (A := .V) (P := (Ty.le (.and (.el 0) (.el 2)) .empty).rename (Ty.up Nat.succ)) rfl (andE₂ hy)
    rw [Ty.inst_up_shift] at hd
    have hdis : Prov Γ₃ (.and (.el 0) (.el 2)) .empty := leE hd
    refine exTrI (φ := .and (.mem 0 3) (.neg (.ex (.and (.mem 0 1) (.mem 0 4))))) (w := 0) hyV ?_
    show Prov Γ₃ .any (Fm.and (.mem 0 2) (.neg (.ex (.and (.mem 0 1) (.mem 0 3))))).tr
    refine andTr (memI (andE₁ hy)) (negTr ?_)
    show Prov Γ₃ (Fm.ex (.and (.mem 0 1) (.mem 0 3))).tr .empty
    refine exTrElim (refl _) (underHyp ?_)
    let Γ₅ := (Fm.and (.mem 0 1) (.mem 0 3)).tr :: Ty.V :: Γ₃
    have hz : Prov Γ₅ .any (Fm.and (.mem 1 2) (.mem 1 4)).tr := hyp0 (Fm.tr_isProp _)
    have h₁ := memE (andTrE₁ hz)
    have h₂ := memE (andTrE₂ hz)
    have hdis' : Prov Γ₅ (.and (.el 2) (.el 4)) .empty := weaken _ (weaken _ hdis)
    exact absurd (x := 1) _ _ (byTaut3 h₁ h₂ hdis' fun v f₁ f₂ f₃ h =>
      f₃ ((Ty.pv_and v _ _).2 ⟨f₁ h, f₂ h⟩))
  exact byTaut3 hf c₁ c₂ fun v f c₁ c₂ h => by
    rcases (Ty.pv_or v _ _).1 (f h) with h' | h'
    · exact (c₁ h').elim
    · exact c₂ h'

/-! ## Infinity -/

theorem memMono {w : Nat} {A B : Ty} (h : Prov Γ A B) : Prov Γ (Ty.mem w A) (Ty.mem w B) :=
  neMono (byTaut1 h fun v f h => by rw [Ty.pv_and] at h ⊢; exact ⟨h.1, f h.2⟩)

theorem memOrI {w : Nat} {A B : Ty} : Prov Γ (.or (Ty.mem w A) (Ty.mem w B)) (Ty.mem w (.or A B)) := by
  have h₁ : Prov Γ (Ty.mem w A) (Ty.mem w (.or A B)) := memMono (byTaut0 fun v h => (Ty.pv_or v _ _).2 (.inl h))
  have h₂ : Prov Γ (Ty.mem w B) (Ty.mem w (.or A B)) := memMono (byTaut0 fun v h => (Ty.pv_or v _ _).2 (.inr h))
  exact byTaut2 h₁ h₂ fun v f₁ f₂ h => by
    rcases (Ty.pv_or v _ _).1 h with h | h
    · exact f₁ h
    · exact f₂ h

theorem empties_V : Prov Γ Ty.empties .V :=
  bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0))

theorem inf_ok : Prov Γ .any infAx.tr := by
  let A : Fm := .ex (.and (.mem 0 1) (.all (.neg (.mem 0 1))))
  let B : Fm := .all (.imp (.mem 0 1) (.ex (.and (.mem 0 2) (.all (.iff (.mem 0 1) (.or (.mem 0 2) (.eq 0 2)))))))
  -- The empty member.
  have hA : Prov (Ty.V :: Γ) (Ty.ne (.and (.el 0) .empties)) A.tr := by
    refine bigElim ?_
    let Γ₂ := Ty.and (.el 0) .empties :: Ty.V :: Γ
    have he : Prov Γ₂ (.sing 0) (.and (.el 1) .empties) := Prov.lookup 0
    have heV : Prov Γ₂ (.sing 0) .V := Prov.trans (andE₂ he) empties_V
    have hemp : Prov Γ₂ (.el 0) .empty := leE (unpack (A := .V) (P := Ty.le (.el 0) .empty) rfl (andE₂ he))
    refine exTrI (φ := .and (.mem 0 2) (.all (.neg (.mem 0 1)))) (w := 0) heV ?_
    show Prov Γ₂ .any (Fm.and (.mem 0 1) (.all (.neg (.mem 0 1)))).tr
    refine andTr (memI (andE₁ he)) (allI (negTr ?_))
    exact memEmpty (B := .any) (anyLe _)
      (byTaut1 (weaken Ty.V hemp) fun v f h => f ((Ty.pv_and v _ _).1 h).2)
  -- The successor of each member.
  have hB : Prov (Ty.V :: Γ) (Ty.all (.el 0) (.ne (.and (.el 1) .succs))) B.tr := by
    refine allI (underHyp ?_)
    show Prov _ .any (Fm.imp (.mem 1 2) (.ex (.and (.mem 0 3) (.all (.iff (.mem 0 1) (.or (.mem 0 3) (.eq 0 3))))))).tr
    refine impTr ?_
    let Γ₄ := (Fm.mem 1 2).tr :: Ty.shift (Ty.all (.el 0) (.ne (.and (.el 1) Ty.succs))) :: Ty.V :: Ty.V :: Γ
    have hx : Prov Γ₄ (.sing 2) (.el 3) := memE (hyp0 rfl)
    have hh : Prov Γ₄ .any (Ty.all (.el 3) (.ne (.and (.el 4) (Ty.succs.rename (Ty.up (· + 3)))))) :=
      Prov.hyp (Γ := Γ₄) 1 rfl
    have hS := Prov.allE hh hx
    refine Prov.trans hS (bigElim ?_)
    let Γ₅ := Ty.and (.el 3) (Ty.big .V (.and (.sing 0) (.eqSet (.el 0) (.or (.el 3) (.sing 3))))) :: Γ₄
    have hy : Prov Γ₅ (.sing 0) (.and (.el 4) (.big .V (.and (.sing 0) (.eqSet (.el 0) (.or (.el 4) (.sing 4)))))) :=
      Prov.lookup 0
    have hyV : Prov Γ₅ (.sing 0) .V :=
      Prov.trans (andE₂ hy) (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0)))
    have heq := unpack (A := .V) (P := Ty.eqSet (.el 0) (.or (.el 4) (.sing 4))) rfl (andE₂ hy)
    have hyx : Prov Γ₅ (.el 0) (.or (.el 3) (.sing 3)) := leE (andE₁ heq)
    have hxy : Prov Γ₅ (.or (.el 3) (.sing 3)) (.el 0) := leE (andE₂ heq)
    refine exTrI (φ := .and (.mem 0 5) (.all (.iff (.mem 0 1) (.or (.mem 0 5) (.eq 0 5))))) (w := 0) hyV ?_
    show Prov Γ₅ .any (Fm.and (.mem 0 4) (.all (.iff (.mem 0 1) (.or (.mem 0 4) (.eq 0 4))))).tr
    refine andTr (memI (andE₁ hy)) (allI (iffTr ?_ ?_))
    · have h₁ : Prov (Ty.V :: Γ₅) (Ty.mem 0 (.el 1)) (.or (Ty.mem 0 (.el 4)) (Ty.mem 0 (.sing 4))) :=
        Prov.trans (memMono (weaken Ty.V hyx)) memOr
      exact byTaut1 h₁ fun v f h => (pv_or v _ _).2 ((Ty.pv_or v _ _).1 (f h))
    · have h₂ : Prov (Ty.V :: Γ₅) (.or (Ty.mem 0 (.el 4)) (Ty.mem 0 (.sing 4))) (Ty.mem 0 (.el 1)) :=
        Prov.trans memOrI (memMono (weaken Ty.V hxy))
      exact byTaut1 h₂ fun v f h => f ((Ty.pv_or v _ _).2 ((pv_or v _ _).1 h))
  refine exTr (φ := .and A B) (Prov.trans infS (bigMono (refl _) ?_))
  exact byTaut2 hA hB fun v f₁ f₂ h => by
    simp only [Ty.pv_and] at h
    exact (pv_and v A B).2 ⟨f₁ h.1, f₂ h.2⟩

/-! ## Replacement -/

theorem Ty.rename_ext {A : Ty} {f g : Nat → Nat} (h : ∀ i, f i = g i) : A.rename f = A.rename g := by
  rw [show f = g from funext h]

theorem Fm.rename_ext {φ : Fm} {f g : Nat → Nat} (h : ∀ i, f i = g i) : φ.rename f = φ.rename g := by
  rw [show f = g from funext h]

/-- `exTr` with any left side. -/
theorem exTrX {X : Ty} {φ : Fm} (h : Prov Γ X (.big .V φ.tr)) : Prov Γ X (Fm.ex φ).tr := by
  have hm : Prov Γ (.big .V φ.tr) (.big .V (Ty.not (Fm.neg φ).tr)) :=
    bigMono (refl _) (byTaut0 fun v h => by simp [h])
  exact byTaut1 (Prov.trans h hm) fun v f hX => by
    have := f hX
    simp only [Fm.ex, pv_neg]
    simp only [Fm.tr, Ty.all, Ty.pv_not, Classical.not_not]
    exact this

section repl
variable (φ : Fm)

def r2 : Nat → Nat := fun | 0 => 1 | 1 => 2 | i + 2 => i + 4
def r3 : Nat → Nat := fun | 0 => 0 | 1 => 2 | i + 2 => i + 4
def r4 : Nat → Nat := fun | 0 => 1 | 1 => 0 | i + 2 => i + 4
def U0 : Fm := .all (.all (.imp (φ.rename r2) (.imp (φ.rename r3) (.eq 1 0))))
def Hyp : Fm := .all (.imp (.mem 0 1) (U0 φ))
def chi : Fm := .ex (.and (.mem 0 3) (φ.rename r4))
/-- The image of `x` (variable `1`), in the scope of `y` (variable `0`). -/
def imgB : Ty := .big .V (.and (.sing 0) (φ.tr.rename (Ty.up (Ty.up (· + 2)))))

/-- In the context `[x ∈ a, h : Hyp, a]`, `φ` is functional at `x`. -/
theorem repl_unique_x :
    Prov (Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ) .any ((U0 φ).rename (Ty.up Nat.succ)).tr := by
  have hh : Prov (Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ) .any ((Hyp φ).rename (· + 2)).tr := by
    have := Prov.hyp (Γ := Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ) 1
      (by simp only [STT.lookup, Ty.shift, TST.Ty.isProp_rename]; exact Fm.tr_isProp _)
    have e : STT.lookup (Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ) 1 = ((Hyp φ).rename (· + 2)).tr := by
      simp only [STT.lookup, Ty.shift, ← Fm.tr_rename, Fm.rename_rename]; rfl
    rw [e] at this; exact this
  have hx : Prov (Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ) (.sing 0) .V :=
    Prov.trans (Prov.lookup 0) (elV (Prov.lookup 2))
  have h₁ := allTrE (φ := (Fm.imp (.mem 0 1) (U0 φ)).rename (Ty.up (· + 2))) hh hx
  have e : ((Fm.imp (.mem 0 1) (U0 φ)).rename (Ty.up (· + 2))).inst 0 =
      Fm.imp (.mem 0 2) ((U0 φ).rename (Ty.up Nat.succ)) := by
    rw [Fm.inst, Fm.rename_rename]
    show ((Fm.imp (.mem 0 1) (U0 φ)).rename _) = _
    simp only [Fm.rename]
    congr 1
    exact Fm.rename_ext fun i => by rcases i with _ | i <;> rfl
  rw [e] at h₁
  exact Prov.trans (memI (Prov.lookup 0)) (impTrE h₁)

/-- The image of `x` has at most one element. -/
theorem repl_unique :
    Prov (imgB φ :: Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ) (imgB φ).shift (.sing 0) := by
  let ρB : Nat → Nat := Ty.up (Ty.up (· + 2))
  let Γc := imgB φ :: Ty.el 1 :: (Hyp φ).tr :: Ty.V :: Γ
  have hUc : Prov Γc .any ((U0 φ).rename (Ty.up Nat.succ)).tr.shift := weaken _ (repl_unique_x φ)
  have hyV : Prov Γc (.sing 0) .V :=
    Prov.trans (Prov.lookup 0) (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0)))
  have φy : Prov Γc .any (φ.tr.rename ρB) := by
    have := unpack (A := .V) (P := (φ.tr.rename ρB).rename (Ty.up Nat.succ))
      (by rw [TST.Ty.isProp_rename, TST.Ty.isProp_rename]; exact Fm.tr_isProp _) (Prov.lookup (Γ := Γc) 0)
    rw [Ty.inst_up_shift] at this; exact this
  refine Prov.trans (selfBig _) (bigElim ?_)
  let Γw := (imgB φ).shift :: Γc
  have hwV : Prov Γw (.sing 0) .V :=
    Prov.trans (Prov.lookup 0) (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0)))
  have φw : Prov Γw .any ((((φ.tr.rename ρB).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ)).inst 0) :=
    unpack (A := .V) (P := ((φ.tr.rename ρB).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ))
      (by rw [TST.Ty.isProp_rename, TST.Ty.isProp_rename, TST.Ty.isProp_rename]; exact Fm.tr_isProp _)
      (Prov.lookup (Γ := Γw) 0)
  have φy' : Prov Γw .any (φ.tr.rename ρB).shift := weaken _ φy
  have hUw : Prov Γw .any ((U0 φ).rename (Nat.succ ∘ Nat.succ ∘ Ty.up Nat.succ)).tr := by
    have := weaken (imgB φ).shift hUc
    simp only [Ty.shift, ← Fm.tr_rename, Fm.rename_rename] at this
    exact this
  -- Instantiate the uniqueness at `w` and `y`.
  have h₁ := allTrE (φ := Fm.all ((Fm.imp (φ.rename r2) (.imp (φ.rename r3) (.eq 1 0))).rename
    (Ty.up (Ty.up (Nat.succ ∘ Nat.succ ∘ Ty.up Nat.succ))))) hUw hwV
  have h₂ := allTrE (φ := ((Fm.imp (φ.rename r2) (.imp (φ.rename r3) (.eq 1 0))).rename
    (Ty.up (Ty.up (Nat.succ ∘ Nat.succ ∘ Ty.up Nat.succ)))).rename (Ty.up (Ty.instVar 0))) h₁ (w := 1)
    (Prov.trans (Prov.lookup 1) (bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0))))
  simp only [Fm.inst, Fm.rename, Fm.rename_rename] at h₂
  have e₁ : φ.rename (Ty.instVar 1 ∘ (Ty.up (Ty.instVar 0) ∘ (Ty.up (Ty.up (Nat.succ ∘ Nat.succ ∘ Ty.up Nat.succ)) ∘ r2))) =
      φ.rename (Ty.instVar 0 ∘ Ty.up Nat.succ ∘ Ty.up Nat.succ ∘ ρB) :=
    Fm.rename_ext fun i => by rcases i with _ | _ | i <;> rfl
  have e₂ : φ.rename (Ty.instVar 1 ∘ (Ty.up (Ty.instVar 0) ∘ (Ty.up (Ty.up (Nat.succ ∘ Nat.succ ∘ Ty.up Nat.succ)) ∘ r3))) =
      φ.rename (Nat.succ ∘ ρB) :=
    Fm.rename_ext fun i => by rcases i with _ | _ | i <;> rfl
  rw [e₁, e₂] at h₂
  have k₁ := impTrE h₂
  have hw' : Prov Γw .any (φ.rename (Ty.instVar 0 ∘ Ty.up Nat.succ ∘ Ty.up Nat.succ ∘ ρB)).tr := by
    rw [Fm.tr_rename]; simpa [Ty.inst, Ty.rename_rename] using φw
  have hy' : Prov Γw .any (φ.rename (Nat.succ ∘ ρB)).tr := by
    rw [Fm.tr_rename]; simpa [Ty.shift, Ty.rename_rename] using φy'
  have k₂ := impTrE (Prov.trans hw' k₁)
  exact singOfEq (Prov.trans hy' k₂)

theorem repl_ok : Prov Γ .any (replAx φ).tr := by
  refine allI (impTr ?_)
  let Γ' := (Hyp φ).tr :: Ty.V :: Γ
  show Prov Γ' .any (Fm.ex (.all (.iff (.mem 0 1) (chi φ)))).tr.shift
  rw [Ty.shift, ← Fm.tr_rename]
  have eχ : (Fm.ex (.all (.iff (.mem 0 1) (chi φ)))).rename Nat.succ =
      Fm.ex (.all (.iff (.mem 0 1) ((chi φ).rename (Ty.up Nat.succ)))) := by
    simp only [Fm.ex, Fm.neg, Fm.iff, Fm.and, Fm.rename, chi, Fm.rename_rename]
    rw [Fm.rename_ext (f := Ty.up (Ty.up (Ty.up Nat.succ)) ∘ r4) (g := Ty.up (Ty.up Nat.succ) ∘ r4)
      fun i => by rcases i with _ | _ | i <;> rfl]
    rfl
  rw [eχ]
  have hB : Prov (Ty.el 1 :: Γ') (imgB φ) .V :=
    bigElim (Prov.trans (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).1) (Prov.lookup 0))
  refine exSetOf (T := .big (.el 1) (imgB φ)) (replS (Prov.lookup 1) hB (repl_unique φ)) ?_ ?_
  · -- Each image is in the refinement, with `x` as the witness.
    refine bigElim ?_
    rw [Rf_shift]
    refine bigMono (refl _) ?_
    let Γ₃ := Ty.V :: Ty.el 1 :: Γ'
    let θ : Fm := (Fm.and (.mem 0 3) (φ.rename r4)).rename (Ty.up (Ty.up (· + 1)))
    have hxV : Prov Γ₃ (.sing 1) .V := Prov.trans (Prov.lookup 1) (elV (Prov.lookup 3))
    have hi : Prov Γ₃ (θ.tr.inst 1) (.big .V θ.tr) := bigIntro (B := θ.tr) 1 hxV
    have eθ : θ.tr.inst 1 = (Fm.and (.mem 1 3) (φ.rename (Ty.up (Ty.up (· + 2))))).tr := by
      simp only [θ, Ty.inst, ← Fm.tr_rename, Fm.rename_rename, Fm.and, Fm.neg, Fm.rename]
      rw [Fm.rename_ext (f := Ty.instVar 1 ∘ (Ty.up (Ty.up (· + 1)) ∘ r4)) (g := Ty.up (Ty.up (· + 2)))
        fun i => by rcases i with _ | _ | i <;> rfl]
      rfl
    rw [eθ] at hi
    have hm : Prov Γ₃ .any (Fm.mem 1 3).tr := memI (Prov.lookup 1)
    have hφ : Prov Γ₃ (φ.tr.rename (Ty.up (Ty.up (· + 2)))) (Fm.and (.mem 1 3) (φ.rename (Ty.up (Ty.up (· + 2))))).tr :=
      byTaut1 hm fun v f h => (pv_and v _ _).2 ⟨f ((Ty.pv_any v).2 trivial), by rw [Fm.tr_rename]; exact h⟩
    have hex : Prov Γ₃ (φ.tr.rename (Ty.up (Ty.up (· + 2)))) (Fm.ex θ).tr := exTrX (Prov.trans hφ hi)
    have eχ' : (Fm.ex θ).tr = ((chi φ).tr).rename (Ty.up (· + 1)) := by
      rw [← Fm.tr_rename]; rfl
    rw [eχ'] at hex
    exact byTaut1 hex fun v f h => by rw [Ty.pv_and] at h ⊢; exact ⟨h.1, f h.2⟩
  · -- An element of the refinement is in the image of its witness.
    rw [Rf_zero]
    refine bigElim ?_
    let θ0 : Fm := .and (.mem 0 3) (φ.rename r4)
    have hx : Prov (Ty.V :: Γ') (.and (.sing 0) (chi φ).tr) (.big .V (.and (Ty.sing 0).shift θ0.tr)) :=
      Prov.trans (byTaut1 (exTrE (φ := θ0) (refl (chi φ).tr)) fun v f h => by
        rw [Ty.pv_and] at h ⊢; exact ⟨h.1, f h.2⟩) (distrib _ _ _)
    refine Prov.trans hx (bigElim ?_)
    let B4 : Ty := (imgB φ).rename (Ty.up (· + 3))
    have hl : Prov (Ty.V :: Ty.V :: Γ') θ0.tr
        ((Ty.sing 1).le (.big (.el 3) (((imgB φ).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ)))) := by
      refine underHyp ?_
      have hθ : Prov (θ0.tr :: Ty.V :: Ty.V :: Γ') .any (Fm.and (.mem 1 4) (φ.rename (Nat.succ ∘ r4))).tr := by
        have := hyp0 (Γ := Ty.V :: Ty.V :: Γ') (Fm.tr_isProp θ0)
        rw [Ty.shift, ← Fm.tr_rename] at this
        simpa [θ0, Fm.and, Fm.neg, Fm.rename, Fm.rename_rename] using this
      have hx'a : Prov (θ0.tr :: Ty.V :: Ty.V :: Γ') (.sing 1) (.el 4) := memE (andTrE₁ hθ)
      have hφ : Prov (θ0.tr :: Ty.V :: Ty.V :: Γ') .any (φ.rename (Nat.succ ∘ r4)).tr := andTrE₂ hθ
      have hi := bigIntro (Γ := (θ0.tr :: Ty.V :: Ty.V :: Γ')) (B := B4) 1 hx'a
      have hyV : Prov (θ0.tr :: Ty.V :: Ty.V :: Γ') (.sing 2) .V := Prov.lookup 2
      let G : Nat → Nat := Ty.up (Ty.instVar 1 ∘ Ty.up (· + 3)) ∘ Ty.up (Ty.up (· + 2))
      have eB : B4.inst 1 = .big .V (.and (.sing 0) (φ.tr.rename G)) := by
        simp only [B4, imgB, Ty.inst, Ty.rename, Ty.and, Ty.V_rename, Ty.rename_rename, Ty.up_comp]
        rw [Ty.rename_ext (f := Ty.up (Ty.instVar 1 ∘ Ty.up ((· + 3) ∘ (· + 2)))) (g := G)
          fun i => by rcases i with _ | _ | i <;> rfl]
        rfl
      rw [eB] at hi
      have hi₂ := bigIntro (Γ := (θ0.tr :: Ty.V :: Ty.V :: Γ')) (B := Ty.and (.sing 0) (φ.tr.rename G)) 2 hyV
      have eφ : (φ.tr.rename G).inst 2 = (φ.rename (Nat.succ ∘ r4)).tr := by
        rw [Ty.inst, Ty.rename_rename, Fm.tr_rename]
        congr 1; funext i; rcases i with _ | _ | i <;> rfl
      have hy : Prov (θ0.tr :: Ty.V :: Ty.V :: Γ') (.sing 2) (.and (.sing 2) ((φ.tr.rename G).inst 2)) := by
        rw [eφ]; exact byTaut1 hφ fun v f h => (Ty.pv_and v _ _).2 ⟨h, f ((Ty.pv_any v).2 trivial)⟩
      have := leI (Prov.trans hy (Prov.trans hi₂ hi))
      have eT : (((imgB φ).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ) = B4 := by
        simp only [B4, Ty.rename_rename, Ty.up_comp]; rfl
      show Prov (θ0.tr :: Ty.V :: Ty.V :: Γ') .any (Ty.le (.sing 2) (.big (.el 4) ((((imgB φ).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ))))
      rw [eT]; exact this
    have := neSelf (Γ := Ty.V :: Ty.V :: Γ')
      (Ty.diff (.sing 1) (.big (.el 3) (((imgB φ).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ))))
    exact byTaut2 hl this fun v f₁ f₂ h => by
      rw [Ty.pv_and] at h
      have hl' : ¬(Ty.diff (.sing 1) (.big (.el 3) (((imgB φ).rename (Ty.up Nat.succ)).rename (Ty.up Nat.succ)))).ne.pv v :=
        f₁ h.2
      exact Classical.byContradiction fun hn => hl' (f₂ ((Ty.pv_and v _ _).2 ⟨h.1, hn⟩))

end repl

/-! ## Choice -/

section choice

def NEf : Fm := .all (.imp (.mem 0 1) (.ex (.mem 0 1)))
def DISJf : Fm := .all (.all (.imp (.mem 1 2) (.imp (.mem 0 2) (.imp (.ex (.and (.mem 0 2) (.mem 0 1))) (.eq 1 0)))))
def Hcf : Fm := .and NEf DISJf

theorem choice_ok : Prov Γ .any choiceAx.tr := by
  refine allI (impTr ?_)
  let Γh := Hcf.tr :: Ty.V :: Γ
  show Prov Γh .any (Fm.ex (.all (.imp (.mem 0 3) (.ex (.and (.mem 0 1) (.and (.mem 0 2)
    (.all (.imp (.and (.mem 0 2) (.mem 0 3)) (.eq 0 1))))))))).tr
  -- Every member is nonempty.
  have hne : Prov (Ty.el 1 :: Γh) .any (Ty.el 0).ne := by
    have hH : Prov (Ty.el 1 :: Γh) .any (Hcf.rename (· + 2)).tr := by
      have := Prov.hyp (Γ := Ty.el 1 :: Γh) 1
        (by simp only [STT.lookup, Ty.shift, TST.Ty.isProp_rename]; exact Fm.tr_isProp _)
      rw [show STT.lookup (Ty.el 1 :: Γh) 1 = (Hcf.rename (· + 2)).tr from by
        simp only [STT.lookup, Ty.shift]; rfl] at this
      exact this
    have hN : Prov (Ty.el 1 :: Γh) .any (Fm.all (.imp (.mem 0 3) (.ex (.mem 0 1)))).tr :=
      andTrE₁ (a := NEf.rename (· + 2)) (b := DISJf.rename (· + 2)) hH
    have hyV : Prov (Ty.el 1 :: Γh) (.sing 0) .V := Prov.trans (Prov.lookup 0) (elV (Prov.lookup 2))
    have h₁ : Prov (Ty.el 1 :: Γh) .any (Fm.imp (.mem 0 2) (.ex (.mem 0 1))).tr := allTrE hN hyV
    have h₂ := Prov.trans (memI (Prov.lookup 0)) (impTrE h₁)
    refine Prov.trans (exTrE h₂) (bigElim ?_)
    exact neMono (byTaut0 fun v h => ((Ty.pv_and v _ _).1 h).2)
  -- Members sharing an element are equal.
  have hdisj : Prov (Ty.el 2 :: Ty.el 1 :: Γh) (Ty.ne (.and (.el 0) (.el 1))) (.ne (.and (.sing 0) (.sing 1))) := by
    let Γd := Ty.el 2 :: Ty.el 1 :: Γh
    have hH : Prov Γd .any (Hcf.rename (· + 3)).tr := by
      have := Prov.hyp (Γ := Γd) 2
        (by simp only [Γd, STT.lookup, Ty.shift, TST.Ty.isProp_rename]; exact Fm.tr_isProp _)
      rw [show STT.lookup Γd 2 = (Hcf.rename (· + 3)).tr from by
        simp only [Γd, STT.lookup, Ty.shift]; rfl] at this
      exact this
    have hD : Prov Γd .any (DISJf.rename (· + 3)).tr :=
      andTrE₂ (a := NEf.rename (· + 3)) (b := DISJf.rename (· + 3)) hH
    have hy : Prov Γd (.sing 1) (.el 3) := Prov.lookup 1
    have hy' : Prov Γd (.sing 0) (.el 3) := Prov.lookup 0
    have hxV : Prov Γd (.sing 3) .V := Prov.lookup 3
    have h₁ := allTrE (φ := Fm.all (.imp (.mem 1 5) (.imp (.mem 0 5) (.imp (.ex (.and (.mem 0 2) (.mem 0 1))) (.eq 1 0)))))
      hD (Prov.trans hy (elV hxV))
    have h₂ := allTrE (φ := (Fm.imp (.mem 1 5) (.imp (.mem 0 5) (.imp (.ex (.and (.mem 0 2) (.mem 0 1))) (.eq 1 0)))).rename
      (Ty.up (Ty.instVar 1))) h₁ (Prov.trans hy' (elV hxV))
    have h₃ : Prov Γd (Fm.ex (.and (.mem 0 2) (.mem 0 1))).tr (Fm.eq 1 0).tr :=
      impTrE (Prov.trans (memI hy') (impTrE (Prov.trans (memI hy) (impTrE h₂))))
    have h₄ : Prov Γd (Ty.ne (.and (.el 0) (.el 1))) (Fm.ex (.and (.mem 0 2) (.mem 0 1))).tr := by
      refine bigElim ?_
      have hz : Prov (Ty.and (.el 0) (.el 1) :: Γd) (.sing 0) (.and (.el 1) (.el 2)) := Prov.lookup 0
      have hzV : Prov (Ty.and (.el 0) (.el 1) :: Γd) (.sing 0) .V :=
        Prov.trans (andE₁ hz) (elV (Prov.trans (Prov.lookup 1) (elV (Prov.lookup 4))))
      exact exTrI (φ := .and (.mem 0 3) (.mem 0 2)) (w := 0) hzV (andTr (memI (andE₂ hz)) (memI (andE₁ hz)))
    exact Prov.trans h₄ (Prov.trans h₃ (neMono (byTaut0 fun v h => by
      rw [Ty.pv_and] at h ⊢; exact ⟨h.2, h.1⟩)))
  have hC := choiceS (Γ := Γh) (x := 1) (Prov.lookup 1) hne hdisj
  refine exTr (Prov.trans hC (bigMono (refl _) (allI (underHyp ?_))))
  show Prov _ .any (Fm.imp (.mem 1 4) (.ex (.and (.mem 0 2) (.and (.mem 0 3)
    (.all (.imp (.and (.mem 0 3) (.mem 0 4)) (.eq 0 1))))))).tr
  refine impTr ?_
  -- Context: [y ∈ x, hyp on c, y, c, h, x].
  let cB : Ty := Ty.all (.el 2) (.and (.ne (.and (.el 0) (.el 1)))
    (.all (.and (.el 0) (.el 1)) (.le (.and (.el 1) (.el 2)) (.sing 0))))
  let Γ7 := (Fm.mem 1 4).tr :: cB.shift :: Ty.V :: Ty.V :: Γh
  have hyx : Prov Γ7 (.sing 2) (.el 5) := memE (hyp0 rfl)
  have hcB : Prov Γ7 .any (Ty.all (.el 5) (.and (.ne (.and (.el 0) (.el 4)))
      (.all (.and (.el 0) (.el 4)) (.le (.and (.el 1) (.el 5)) (.sing 0))))) := Prov.hyp (Γ := Γ7) 1 rfl
  have hR := Prov.allE hcB hyx
  have hne7 : Prov Γ7 .any (Ty.ne (.and (.el 2) (.el 3))) := andE₁ hR
  have hu7 : Prov Γ7 .any (Ty.all (.and (.el 2) (.el 3)) (.le (.and (.el 3) (.el 4)) (.sing 0))) := andE₂ hR
  refine Prov.trans hne7 (bigElim ?_)
  let Γz := Ty.and (.el 2) (.el 3) :: Γ7
  have hz : Prov Γz (.sing 0) (.and (.el 3) (.el 4)) := Prov.lookup 0
  have hzV : Prov Γz (.sing 0) .V := Prov.trans (andE₁ hz) (elV (Prov.lookup 3))
  have hz1 : Prov Γz (.and (.el 3) (.el 4)) (.sing 0) := leE (Prov.allE (weaken _ hu7) hz)
  refine exTrI (φ := .and (.mem 0 4) (.and (.mem 0 5) (.all (.imp (.and (.mem 0 5) (.mem 0 6)) (.eq 0 1)))))
    (w := 0) hzV ?_
  show Prov Γz .any (Fm.and (.mem 0 3) (.and (.mem 0 4) (.all (.imp (.and (.mem 0 4) (.mem 0 5)) (.eq 0 1))))).tr
  refine andTr (memI (andE₁ hz)) (andTr (memI (andE₂ hz)) (allI (impTr ?_)))
  let Γq := (Fm.and (.mem 0 4) (.mem 0 5)).tr :: Ty.V :: Γz
  have hq : Prov Γq .any (Fm.and (.mem 1 5) (.mem 1 6)).tr := hyp0 (Fm.tr_isProp _)
  have hq₁ : Prov Γq (.sing 1) (.and (.el 5) (.el 6)) :=
    byTaut2 (memE (andTrE₁ hq)) (memE (andTrE₂ hq)) fun v f₁ f₂ h => (Ty.pv_and v _ _).2 ⟨f₁ h, f₂ h⟩
  have hz1' : Prov Γq (.and (.el 5) (.el 6)) (.sing 2) := weaken _ (weaken _ hz1)
  exact memI (Prov.trans hq₁ hz1')

end choice

/-! ## The translation theorem -/

/-- **ZFC is derivable in the core.** Every proof of natural deduction for ZFC becomes a
derivation of the corresponding inclusion. -/
theorem Pf.translate {Δ : Nat} {H : List Fm} {φ : Fm} (h : Pf Δ H φ) :
    Prov (ctxOf Δ) (conj (H.map Fm.tr)) φ.tr := by
  induction h with
  | hyp hm => exact byTaut0 fun v hH => (pv_conj v _).1 hH _ (List.mem_map_of_mem hm)
  | @impI Δ H φ ψ _ ih =>
    exact byTaut1 ih fun v f hH => (pv_imp v φ ψ).2 fun hφ => f ((Ty.pv_and v _ _).2 ⟨hφ, hH⟩)
  | @impE Δ H φ ψ _ _ ih₁ ih₂ =>
    exact byTaut2 ih₁ ih₂ fun v f₁ f₂ hH => (pv_imp v φ ψ).1 (f₁ hH) (f₂ hH)
  | @byContra Δ H φ _ ih =>
    exact byTaut1 ih fun v f hH => Classical.byContradiction fun hφ =>
      f ((Ty.pv_and v _ _).2 ⟨(pv_neg v φ).2 hφ, hH⟩)
  | @allI Δ H φ _ ih =>
    rw [conj_shift] at ih
    exact Prov.allI ih
  | @allE Δ H φ x _ hx ih => exact allTrE ih (lookupV hx)
  | eqRefl x => exact ofAny (Prov.eqRefl x)
  | @eqSubst Δ H x y φ _ _ ih₁ ih₂ =>
    refine underHyp ?_
    have hX := hyp0 (Γ := ctxOf Δ) (conj_tr_isProp H)
    have he : Prov (conj (H.map Fm.tr) :: ctxOf Δ) (.sing (x + 1)) (.sing (y + 1)) :=
      singOfEq (Prov.trans hX (weaken _ ih₁))
    have hr := rewrite (φ.tr.rename (Ty.up Nat.succ)) he
    have h₂ := Prov.trans hX (weaken _ ih₂)
    rw [Fm.inst, Fm.tr_rename, ← Ty.inst, Ty.shift_inst] at h₂
    rw [Fm.inst, Fm.tr_rename, ← Ty.inst, Ty.shift_inst]
    exact Prov.trans h₂ hr
  | ext => exact ofAny ext_ok
  | sep φ => exact ofAny (sep_ok φ)
  | pair => exact ofAny pair_ok
  | union => exact ofAny union_ok
  | power => exact ofAny power_ok
  | inf => exact ofAny inf_ok
  | found => exact ofAny found_ok
  | repl φ => exact ofAny (repl_ok φ)
  | choice => exact ofAny choice_ok

/-- A theorem of ZFC is a derivable proposition of the core, hence true in its model. -/
theorem Pf.valid {φ : Fm} (h : Pf 0 [] φ) : Sub [] .any φ.tr := (Pf.translate h).sound

/-- ZFC is consistent, relative to Lean. -/
theorem Pf.consistent : ¬Pf 0 [] .bot := fun h => Prov.consistent (Pf.translate h)

/-! ## Adequacy -/

/-- The standard interpretation in the model: quantifiers range over pure sets, `∈` is
membership and `=` is extensional equality. -/
def Fm.sat (ρ : Env) : Fm → Prop
  | .mem x y => Mem (ρ x) (ρ y)
  | .eq x y => Ext (ρ x) (ρ y)
  | .bot => False
  | .imp φ ψ => φ.sat ρ → ψ.sat ρ
  | .all φ => ∀ u, Pure u → φ.sat (u ⊳ ρ)

/-- **Adequacy.** A translated formula holds exactly when the formula is true in the pure sets of
the model, so `Pf.translate` derives the intended statements. -/
theorem den_tr (φ : Fm) : ∀ (ρ : Env) (v : D), den φ.tr ρ η₀ v ↔ φ.sat ρ := by
  induction φ with
  | mem x y => intro ρ v; simp only [Fm.tr, Fm.sat, den_mem ρ η₀_closed, den]
  | eq x y =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, eqP, den_ne, den_and, den]
    exact ⟨fun ⟨u, h₁, h₂⟩ => h₁.symm.trans h₂, fun h => ⟨_, Ext.refl _, h⟩⟩
  | bot => intro ρ v; simp [Fm.tr, Fm.sat, den]
  | imp φ ψ ihφ ihψ =>
    intro ρ v
    simp only [Fm.tr, Fm.sat, den, ihφ ρ v, ihψ ρ v]
    exact ⟨fun h hφ => h.resolve_left (Classical.not_not.2 hφ), fun h =>
      (Classical.em (φ.sat ρ)).elim (fun hφ => .inr (h hφ)) .inl⟩
  | all φ ih => intro ρ v; simp only [Fm.tr, Fm.sat, den_all, den_V, ih]

end STT.ZF
