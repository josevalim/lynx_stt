import STT.Rank

/-!
# Semantics of types

A type denotes a predicate on values, given an environment `ρ` for value variables and `η` for
type variables. Every type denotes a closed predicate (`den_closed`), and depends on its value
variables only up to extensional equality (`den_env`). `μ` is the least closed prefixpoint.
-/

namespace STT

abbrev Env := Nat → D
abbrev TEnv := Nat → D → Prop

def den : Ty → Env → TEnv → D → Prop
  | .atom a, _, _, v => v = .atom a
  | .atoms, _, _, v => ∃ a, v = .atom a
  | .num n, _, _, v => v = .int n
  | .ints, _, _, v => ∃ n, v = .int n
  | .prod A B, ρ, η, v => ∃ a b, v = .pair a b ∧ den A ρ η a ∧ den B ρ η b
  | .arr A B, ρ, η, v => (∃ σ b, v = .clo σ b) ∧ ∀ u, den A ρ η u → ∀ w, Apply v u w → den B ρ η w
  | .or A B, ρ, η, v => den A ρ η v ∨ den B ρ η v
  | .not A, ρ, η, v => ¬den A ρ η v
  | .empty, _, _, _ => False
  | .tvar X, _, η, v => η X v
  | .mu A, ρ, η, v => ∀ X : D → Prop, Closed X → (∀ w, den A ρ (X ⊳ η) w → X w) → X v
  | .sing x, ρ, _, v => Ext v (ρ x)
  | .big A B, ρ, η, v => ∃ u, den A ρ η u ∧ den B (u ⊳ ρ) η v
  | .univ n, _, _, v => IsSet v ∧ Rk v (n + 1)
  | .el x, ρ, _, v => Mem v (ρ x)
  | .val t, _, _, v => ∃ w, Eval (fun _ => default) t w ∧ Ext v w

@[simp] theorem den_any (ρ : Env) (η : TEnv) (v : D) : den .any ρ η v := fun h => h

@[simp] theorem den_and (A B : Ty) (ρ : Env) (η : TEnv) (v : D) :
    den (.and A B) ρ η v ↔ den A ρ η v ∧ den B ρ η v := by
  simp only [Ty.and, den]
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun h' => h (.inl h'), Classical.byContradiction fun h' => h (.inr h')⟩
  · rintro ⟨h₁, h₂⟩ (h | h) <;> contradiction

@[simp] theorem den_diff (A B : Ty) (ρ : Env) (η : TEnv) (v : D) :
    den (.diff A B) ρ η v ↔ den A ρ η v ∧ ¬den B ρ η v := by
  simp [Ty.diff, den]

/-! ## Renaming and substitution -/

theorem cons_comp_up (u : D) (ρ : Env) (r : Nat → Nat) : (u ⊳ ρ) ∘ Ty.up r = u ⊳ (ρ ∘ r) := by
  funext n; cases n <;> rfl

theorem tcons_comp_up (X : D → Prop) (η : TEnv) (r : Nat → Nat) :
    (X ⊳ η) ∘ Ty.up r = X ⊳ (η ∘ r) := by
  funext n; cases n <;> rfl

theorem den_rename (A : Ty) : ∀ (r : Nat → Nat) (ρ : Env) (η : TEnv) (v : D),
    den (A.rename r) ρ η v ↔ den A (ρ ∘ r) η v := by
  induction A with
  | atom | atoms | num | ints | empty | tvar | univ | val => intros; rfl
  | sing | el => intros; rfl
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb =>
    intros; simp only [Ty.rename, den, iha, ihb]
  | not A ih => intros; simp only [Ty.rename, den, ih]
  | mu A ih => intros; simp only [Ty.rename, den, ih]
  | big A B iha ihb =>
    intros; simp only [Ty.rename, den, iha, ihb, cons_comp_up]

theorem den_shift (A : Ty) (u : D) (ρ : Env) (η : TEnv) (v : D) :
    den A.shift (u ⊳ ρ) η v ↔ den A ρ η v := by
  rw [Ty.shift, den_rename]; rfl

theorem den_inst (B : Ty) (x : Nat) (ρ : Env) (η : TEnv) (v : D) :
    den (B.inst x) ρ η v ↔ den B (ρ x ⊳ ρ) η v := by
  rw [Ty.inst, den_rename]
  have : ρ ∘ Ty.instVar x = ρ x ⊳ ρ := by funext n; cases n <;> rfl
  rw [this]

theorem den_trename (A : Ty) : ∀ (r : Nat → Nat) (ρ : Env) (η : TEnv) (v : D),
    den (A.trename r) ρ η v ↔ den A ρ (η ∘ r) v := by
  induction A with
  | atom | atoms | num | ints | empty | tvar | univ | sing | el | val => intros; rfl
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb | big A B iha ihb =>
    intros; simp only [Ty.trename, den, iha, ihb]
  | not A ih => intros; simp only [Ty.trename, den, ih]
  | mu A ih => intros; simp only [Ty.trename, den, ih, tcons_comp_up]

theorem den_tsub (A : Ty) : ∀ (σ : Nat → Ty) (ρ : Env) (η : TEnv),
    den (A.tsub σ) ρ η = den A ρ (fun X => den (σ X) ρ η) := by
  induction A with
  | atom | atoms | num | ints | empty | tvar | univ | sing | el | val => intros; rfl
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb =>
    intros; simp only [Ty.tsub, den, iha, ihb]
  | not A ih => intros; simp only [Ty.tsub, den, ih]
  | mu A ih =>
    intro σ ρ η
    funext v
    simp only [Ty.tsub, den, ih]
    have : ∀ X : D → Prop, (fun Y => den (Ty.tup σ Y) ρ (X ⊳ η)) = X ⊳ fun Y => den (σ Y) ρ η := by
      intro X; funext Y w; cases Y with
      | zero => rfl
      | succ Y => exact propext (den_trename _ _ _ _ _)
    simp only [this]
  | big A B iha ihb =>
    intro σ ρ η
    funext v
    simp only [Ty.tsub, den, iha, ihb]
    have : ∀ u, (fun X => den (σ X).shift (u ⊳ ρ) η) = fun X => den (σ X) ρ η := by
      intro u; funext X w; exact propext (den_shift _ _ _ _ _)
    simp only [this]

theorem den_open1 (A P : Ty) (ρ : Env) (η : TEnv) :
    den (A.open1 P) ρ η = den A ρ (den P ρ η ⊳ η) := by
  rw [Ty.open1, den_tsub]
  congr 1; funext X; cases X <;> rfl

/-! ## Closure under extensional equality -/

theorem den_closed (A : Ty) : ∀ (ρ : Env) (η : TEnv), (∀ X, Closed (η X)) → Closed (den A ρ η) := by
  induction A with
  | atom => intro _ _ _ v w hv e; subst hv; exact Ext.atom_iff.1 e
  | atoms => intro _ _ _ v w ⟨a, hv⟩ e; subst hv; exact ⟨a, Ext.atom_iff.1 e⟩
  | num => intro _ _ _ v w hv e; subst hv; exact Ext.int_iff.1 e
  | ints => intro _ _ _ v w ⟨n, hv⟩ e; subst hv; exact ⟨n, Ext.int_iff.1 e⟩
  | prod A B iha ihb =>
    intro ρ η hη v w ⟨a, b, hv, ha, hb⟩ e
    subst hv
    obtain ⟨c, d, rfl, e₁, e₂⟩ := e.pair_inv
    exact ⟨c, d, rfl, iha ρ η hη _ _ ha e₁, ihb ρ η hη _ _ hb e₂⟩
  | arr A B _ ihb =>
    intro ρ η hη v w ⟨⟨σ, b, hv⟩, hf⟩ e
    subst hv
    refine ⟨e.clo_inv, fun u hu r' hr' => ?_⟩
    obtain ⟨r, hr, e'⟩ := e.symm.apply hr'
    exact ihb ρ η hη _ _ (hf u hu r hr) e'.symm
  | or A B iha ihb =>
    intro ρ η hη v w hv e
    rcases hv with h | h
    · exact .inl (iha ρ η hη _ _ h e)
    · exact .inr (ihb ρ η hη _ _ h e)
  | not A ih => intro ρ η hη v w hv e hw; exact hv (ih ρ η hη _ _ hw e.symm)
  | empty => intro _ _ _ _ _ h; exact h.elim
  | tvar X => intro _ η hη v w hv e; exact hη X v w hv e
  | mu A _ => intro _ _ _ v w hv e X hX hpre; exact hX v w (hv X hX hpre) e
  | sing x => intro ρ _ _ v w hv e; exact e.symm.trans hv
  | big A B _ ihb =>
    intro ρ η hη v w ⟨u, hu, hv⟩ e
    exact ⟨u, hu, ihb (u ⊳ ρ) η hη v w hv e⟩
  | univ n => intro _ _ _ v w ⟨hs, hr⟩ e; exact ⟨hs.ext e, hr.ext e⟩
  | el x => intro _ _ _ v w hv e; exact hv.left e
  | val t => intro _ _ _ v w ⟨u, hu, e'⟩ e; exact ⟨u, hu, e.symm.trans e'⟩

/-- The empty environment of type variables. -/
def η₀ : TEnv := fun _ _ => False

theorem η₀_closed : ∀ X, Closed (η₀ X) := fun _ _ _ h _ => h

theorem closed_tcons {X : D → Prop} {η : TEnv} (hX : Closed X) (hη : ∀ Y, Closed (η Y)) :
    ∀ Y, Closed ((X ⊳ η) Y)
  | 0 => hX
  | Y + 1 => hη Y

/-! ## Invariance under extensional equality of the environment -/

def EnvExt (ρ ρ' : Env) : Prop := ∀ i, Ext (ρ i) (ρ' i)

theorem EnvExt.cons {ρ ρ' : Env} (h : EnvExt ρ ρ') (u : D) : EnvExt (u ⊳ ρ) (u ⊳ ρ')
  | 0 => Ext.refl u
  | i + 1 => h i

theorem den_env (A : Ty) : ∀ (ρ ρ' : Env) (η : TEnv), EnvExt ρ ρ' → ∀ v,
    den A ρ η v ↔ den A ρ' η v := by
  induction A with
  | atom | atoms | num | ints | empty | tvar | univ | val => intros; rfl
  | prod A B iha ihb =>
    intro ρ ρ' η h v; simp only [den, iha ρ ρ' η h, ihb ρ ρ' η h]
  | arr A B iha ihb =>
    intro ρ ρ' η h v; simp only [den, iha ρ ρ' η h, ihb ρ ρ' η h]
  | or A B iha ihb =>
    intro ρ ρ' η h v; simp only [den, iha ρ ρ' η h, ihb ρ ρ' η h]
  | not A ih => intro ρ ρ' η h v; simp only [den, ih ρ ρ' η h]
  | mu A ih =>
    intro ρ ρ' η h v; simp only [den]
    exact forall_congr' fun X => imp_congr_right fun _ =>
      imp_congr_left (forall_congr' fun w => imp_congr_left (ih ρ ρ' (X ⊳ η) h w))
  | sing x => intro ρ ρ' η h v; exact ⟨fun e => e.trans (h x), fun e => e.trans (h x).symm⟩
  | big A B iha ihb =>
    intro ρ ρ' η h v; simp only [den, iha ρ ρ' η h, ihb _ _ η (h.cons _)]
  | el x => intro ρ ρ' η h v; exact ⟨fun m => m.right (h x), fun m => m.right (h x).symm⟩

/-! ## Polarity and monotonicity -/

def Mono (p : Bool) (x y : Prop) : Prop := if p then x → y else y → x

theorem den_pol (A : Ty) : ∀ (p : Bool) (X : Nat) (η η' : TEnv), A.pol p X = true →
    (∀ Y, Y ≠ X → η Y = η' Y) → (∀ v, η X v → η' X v) → ∀ ρ v,
    Mono p (den A ρ η v) (den A ρ η' v) := by
  induction A with
  | atom | atoms | num | ints | empty | univ | sing | el | val =>
    intro p _ _ _ _ _ _ _ _; cases p <;> exact id
  | tvar Y =>
    intro p X η η' hp he hX ρ v
    by_cases hY : Y = X
    · subst hY
      cases p <;> simp [Ty.pol] at hp
      exact hX v
    · cases p <;> simp [Mono, den, he Y hY]
  | prod A B iha ihb =>
    intro p X η η' hp he hX ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p X η η' hp.1 he hX ρ
    have hb := ihb p X η η' hp.2 he hX ρ
    cases p <;> simp only [Mono, den] at ha hb ⊢ <;>
      rintro ⟨a, b, rfl, h₁, h₂⟩ <;> exact ⟨a, b, rfl, ha _ h₁, hb _ h₂⟩
  | or A B iha ihb =>
    intro p X η η' hp he hX ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p X η η' hp.1 he hX ρ v
    have hb := ihb p X η η' hp.2 he hX ρ v
    cases p <;> simp only [Mono, den] at ha hb ⊢ <;> exact Or.imp ha hb
  | not A ih =>
    intro p X η η' hp he hX ρ v
    simp only [Ty.pol] at hp
    have h := ih (!p) X η η' hp he hX ρ v
    cases p <;> simp only [Mono, den, Bool.not_false, Bool.not_true] at h ⊢ <;>
      exact fun h₁ h₂ => h₁ (h h₂)
  | arr A B iha ihb =>
    intro p X η η' hp he hX ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha (!p) X η η' hp.1 he hX ρ
    have hb := ihb p X η η' hp.2 he hX ρ
    cases p <;> simp only [Mono, den, Bool.not_false, Bool.not_true] at ha hb ⊢ <;>
      exact fun ⟨hc, hf⟩ => ⟨hc, fun u hu w hw => hb w (hf u (ha u hu) w hw)⟩
  | mu A ih =>
    intro p X η η' hp he hX ρ v
    simp only [Ty.pol] at hp
    have he' : ∀ (Z : D → Prop) Y, Y ≠ X + 1 → (Z ⊳ η) Y = (Z ⊳ η') Y := by
      intro Z Y hY; cases Y with
      | zero => rfl
      | succ Y => exact he Y (fun h => hY (by rw [h]))
    have h := fun Z => ih p (X + 1) (Z ⊳ η) (Z ⊳ η') hp (he' Z) hX ρ
    cases p <;> simp only [Mono, den] at h ⊢
    · exact fun hv Z hZ hpre => hv Z hZ fun w hw => hpre w (h Z w hw)
    · exact fun hv Z hZ hpre => hv Z hZ fun w hw => hpre w (h Z w hw)
  | big A B iha ihb =>
    intro p X η η' hp he hX ρ v
    simp only [Ty.pol, Bool.and_eq_true] at hp
    have ha := iha p X η η' hp.1 he hX ρ
    have hb := fun u => ihb p X η η' hp.2 he hX (u ⊳ ρ)
    cases p <;> simp only [Mono, den] at ha hb ⊢ <;> rintro ⟨u, hu, hv⟩ <;>
      exact ⟨u, ha u hu, hb u v hv⟩

theorem den_mono0 {A : Ty} (hA : A.pol true 0 = true) {X Y : D → Prop} (h : ∀ v, X v → Y v)
    (ρ : Env) (η : TEnv) (v : D) : den A ρ (X ⊳ η) v → den A ρ (Y ⊳ η) v := by
  have := den_pol A true 0 (X ⊳ η) (Y ⊳ η) hA
    (fun Z hZ => by cases Z with | zero => exact absurd rfl hZ | succ => rfl) h ρ v
  simpa [Mono] using this

/-! ## Least fixpoints -/

theorem mu_fold {A : Ty} (hA : A.pol true 0 = true) (ρ : Env) (η : TEnv) (v : D)
    (h : den (A.open1 (.mu A)) ρ η v) : den (.mu A) ρ η v := by
  rw [den_open1] at h
  intro X hX hpre
  exact hpre v (den_mono0 hA (fun w hw => hw X hX hpre) ρ η v h)

theorem mu_unfold {A : Ty} (hA : A.pol true 0 = true) (ρ : Env) {η : TEnv} (hη : ∀ X, Closed (η X))
    (v : D) (h : den (.mu A) ρ η v) : den (A.open1 (.mu A)) ρ η v := by
  rw [den_open1]
  have hM := den_closed (.mu A) ρ η hη
  refine h _ (den_closed A ρ _ (closed_tcons hM hη)) fun w hw => ?_
  refine den_mono0 hA (fun w hw => ?_) ρ η w hw
  exact mu_fold hA ρ η w (by rw [den_open1]; exact hw)

theorem mu_park {A P : Ty} (ρ : Env) {η : TEnv} (hη : ∀ X, Closed (η X))
    (hP : ∀ w, den (A.open1 P) ρ η w → den P ρ η w) (v : D) (h : den (.mu A) ρ η v) :
    den P ρ η v := by
  rw [den_open1] at hP
  exact h _ (den_closed P ρ η hη) hP

end STT
