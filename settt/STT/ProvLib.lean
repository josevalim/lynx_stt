import STT.Prov

/-!
# Derived rules of the calculus

Theorems that build `Prov` derivations from its rules: transitivity, quantifiers, equality,
membership, inclusion as a proposition, and monotonicity of the binder.
-/

namespace STT

/-- `x = y`. -/
def eqP (x y : Nat) : Ty := Ty.ne (.and (.sing x) (.sing y))

/-! ## Renaming -/

theorem Ty.up_comp (r s : Nat → Nat) : Ty.up r ∘ Ty.up s = Ty.up (r ∘ s) := by
  funext n; cases n <;> rfl

theorem Ty.rename_rename (A : Ty) : ∀ r s : Nat → Nat, (A.rename s).rename r = A.rename (r ∘ s) := by
  induction A with
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb =>
    intro r s; simp only [Ty.rename, iha, ihb]
  | not A ih | mu A ih => intro r s; simp only [Ty.rename, ih]
  | big A B iha ihb => intro r s; simp only [Ty.rename, iha, ihb, Ty.up_comp]
  | _ => intros; rfl

theorem Ty.up_id : Ty.up id = id := by funext n; cases n <;> rfl

theorem Ty.rename_id (A : Ty) : A.rename id = A := by
  induction A with
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb => simp only [Ty.rename, iha, ihb]
  | not A ih | mu A ih => simp only [Ty.rename, ih]
  | big A B iha ihb => simp only [Ty.rename, iha, Ty.up_id, ihb]
  | _ => rfl

theorem Ty.inst_up_shift (B : Ty) : (B.rename (Ty.up Nat.succ)).inst 0 = B := by
  rw [Ty.inst, Ty.rename_rename]
  have : Ty.instVar 0 ∘ Ty.up Nat.succ = id := by funext n; cases n <;> rfl
  rw [this, Ty.rename_id]

theorem Ty.shift_inst (B : Ty) (x : Nat) : (B.inst x).shift = (B.rename (Ty.up Nat.succ)).inst (x + 1) := by
  simp only [Ty.shift, Ty.inst, Ty.rename_rename]
  congr 1; funext n; cases n <;> rfl

/-! ## Propositional values -/

@[simp] theorem Ty.pv_or (v : Ty → Prop) (A B : Ty) : (Ty.or A B).pv v ↔ A.pv v ∨ B.pv v := Iff.rfl
@[simp] theorem Ty.pv_not (v : Ty → Prop) (A : Ty) : (Ty.not A).pv v ↔ ¬A.pv v := Iff.rfl
@[simp] theorem Ty.pv_empty (v : Ty → Prop) : Ty.empty.pv v ↔ False := Iff.rfl
@[simp] theorem Ty.pv_any (v : Ty → Prop) : Ty.any.pv v ↔ True := by simp [Ty.any]
@[simp] theorem Ty.pv_and (v : Ty → Prop) (A B : Ty) : (Ty.and A B).pv v ↔ A.pv v ∧ B.pv v := by
  simp only [Ty.and, Ty.pv_not, Ty.pv_or, not_or, Classical.not_not]

namespace Prov
variable {Γ : Ctx}

theorem byTaut0 {A B : Ty} (ht : ∀ v, A.pv v → B.pv v) : Prov Γ A B :=
  .taut [] (fun _ h => nomatch h) fun v _ => ht v

theorem byTaut1 {A B F G : Ty} (h : Prov Γ F G) (ht : ∀ v, (F.pv v → G.pv v) → A.pv v → B.pv v) :
    Prov Γ A B :=
  .taut [(F, G)] (by simp [h]) fun v hv => ht v (hv _ List.mem_cons_self)

theorem byTaut2 {A B F₁ G₁ F₂ G₂ : Ty} (h₁ : Prov Γ F₁ G₁) (h₂ : Prov Γ F₂ G₂)
    (ht : ∀ v, (F₁.pv v → G₁.pv v) → (F₂.pv v → G₂.pv v) → A.pv v → B.pv v) : Prov Γ A B :=
  .taut [(F₁, G₁), (F₂, G₂)] (by simp [h₁, h₂]) fun v hv =>
    ht v (hv _ List.mem_cons_self) (hv _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem byTaut3 {A B F₁ G₁ F₂ G₂ F₃ G₃ : Ty} (h₁ : Prov Γ F₁ G₁) (h₂ : Prov Γ F₂ G₂) (h₃ : Prov Γ F₃ G₃)
    (ht : ∀ v, (F₁.pv v → G₁.pv v) → (F₂.pv v → G₂.pv v) → (F₃.pv v → G₃.pv v) → A.pv v → B.pv v) :
    Prov Γ A B :=
  .taut [(F₁, G₁), (F₂, G₂), (F₃, G₃)] (by simp [h₁, h₂, h₃]) fun v hv =>
    ht v (hv _ List.mem_cons_self) (hv _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (hv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem refl (A : Ty) : Prov Γ A A := byTaut0 fun _ h => h

theorem trans {A B C : Ty} (h₁ : Prov Γ A B) (h₂ : Prov Γ B C) : Prov Γ A C :=
  byTaut2 h₁ h₂ fun _ f₁ f₂ hA => f₂ (f₁ hA)

/-- Reason under a hypothesis `X`: a fresh variable of type `X`. -/
theorem underHyp {X C : Ty} (h : Prov (X :: Γ) .any C.shift) : Prov Γ X C :=
  trans (neSelf X) (bigElim h)

theorem allI {X A B : Ty} (h : Prov (A :: Γ) X.shift B) : Prov Γ X (A.all B) := by
  have h₁ : Prov Γ (.and X (.big A (.not B))) (.big A (.and X.shift (.not B))) := distrib X A (.not B)
  have h₂ : Prov Γ (.big A (.and X.shift (.not B))) .empty :=
    bigElim (byTaut1 h fun v f h' => by
      simp only [Ty.pv_and, Ty.pv_not] at h'; exact h'.2 (f h'.1))
  exact byTaut2 h₁ h₂ fun v f₁ f₂ hX hb => f₂ (f₁ ((Ty.pv_and v _ _).2 ⟨hX, hb⟩))

theorem allE {X A B : Ty} {x : Nat} (h : Prov Γ X (A.all B)) (hx : Prov Γ (.sing x) A) :
    Prov Γ X (B.inst x) := by
  have h₂ : Prov Γ (Ty.not (B.inst x)) (.big A (.not B)) := bigIntro (B := .not B) x hx
  exact byTaut2 h h₂ fun v f₁ f₂ hX => Classical.byContradiction fun hB => f₁ hX (f₂ hB)

theorem memI {x : Nat} {A : Ty} (h : Prov Γ (.sing x) A) : Prov Γ .any (Ty.mem x A) :=
  bigIntro (B := .any) x (byTaut1 h fun v f hx => (Ty.pv_and v _ _).2 ⟨hx, f hx⟩)

theorem memE {x : Nat} {A : Ty} (h : Prov Γ .any (Ty.mem x A)) : Prov Γ (.sing x) A :=
  byTaut2 h (singAtom x A) fun v f₁ f₂ hx =>
    f₂ ((Ty.pv_and v _ _).2 ⟨hx, f₁ ((Ty.pv_any v).2 trivial)⟩)

theorem eqRefl (x : Nat) : Prov Γ .any (eqP x x) := memI (refl _)

theorem singOfEq {x y : Nat} (h : Prov Γ .any (eqP x y)) : Prov Γ (.sing x) (.sing y) := memE h

theorem bigNe (A B : Ty) : Prov Γ (.big A B) A.ne := by
  refine bigElim ?_
  have : Prov (A :: Γ) (Ty.any.inst 0) (.big A.shift .any) := bigIntro (B := .any) 0 (lookup 0)
  exact trans (byTaut0 fun v _ => (Ty.pv_any v).2 trivial) this

theorem neMono {A B : Ty} (h : Prov Γ A B) : Prov Γ A.ne B.ne := by
  refine bigElim ?_
  exact bigIntro (B := .any) 0 (trans (lookup 0) (weaken A h))

theorem bigMono {A A' B B' : Ty} (hA : Prov Γ A A') (hB : Prov (A :: Γ) B B') :
    Prov Γ (.big A B) (.big A' B') := by
  refine bigElim ?_
  have := bigIntro (B := B'.rename (Ty.up Nat.succ)) 0 (trans (lookup 0) (weaken A hA))
  rw [Ty.inst_up_shift] at this
  exact trans hB this

theorem leI {A B : Ty} (h : Prov Γ A B) : Prov Γ .any (A.le B) := by
  have h₁ : Prov Γ (Ty.diff A B).ne .empty := by
    refine bigElim (absurd (x := 0) _ _ ?_)
    refine byTaut2 (lookup (Γ := Ty.diff A B :: Γ) 0) (weaken (Ty.diff A B) h) fun v f₁ f₂ h0 => ?_
    have : (Ty.diff A.shift B.shift).pv v := f₁ h0
    simp only [Ty.diff, Ty.pv_and, Ty.pv_not] at this
    exact this.2 (f₂ this.1)
  exact byTaut1 h₁ fun v f _ => f

theorem leE {A B : Ty} (h : Prov Γ .any (A.le B)) : Prov Γ A B :=
  byTaut2 h (neSelf (Ty.diff A B)) fun v f₁ f₂ hA => Classical.byContradiction fun hB =>
    f₁ ((Ty.pv_any v).2 trivial) (f₂ ((Ty.pv_and v _ _).2 ⟨hA, hB⟩))

end Prov

end STT
