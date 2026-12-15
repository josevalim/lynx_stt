import STT.Sets

/-!
# Minimality

Each of the three formers is necessary: without it, a basic statement cannot be expressed by any
type, whatever the other formers.

* Without singletons, `x = y` is not expressible: such types cannot tell which atoms variables
  hold (`sing_necessary`).
* Without `⋃`, "the set `x` has a member" is not expressible: such types decide the membership
  of an atom locally (`big_necessary`).
* Without `el`, `x ∈ y` is not expressible: such types cannot see inside sets
  (`el_necessary`, in `MinimalEl.lean`).

And `univ` is definable from the others (`den_univDef`), as is the type `V` of pure sets.
-/

namespace STT

/-! ## Singletons -/

def Ty.noSing : Ty → Bool
  | .prod A B | .arr A B | .or A B | .big A B => A.noSing && B.noSing
  | .not A | .mu A => A.noSing
  | .sing _ => false
  | _ => true

/-- Environments that differ only at variables holding non-sets. -/
def AtomsOnly (ρ ρ' : Env) : Prop := ∀ i, ρ i = ρ' i ∨ (¬IsSet (ρ i) ∧ ¬IsSet (ρ' i))

theorem AtomsOnly.cons {ρ ρ' : Env} (h : AtomsOnly ρ ρ') (u : D) : AtomsOnly (u ⊳ ρ) (u ⊳ ρ')
  | 0 => .inl rfl
  | i + 1 => h i

theorem mem_nonset {m s : D} (h : ¬IsSet s) : ¬Mem m s := by
  cases s <;> simp_all [IsSet, Mem]

theorem den_noSing (A : Ty) (hA : A.noSing = true) : ∀ (ρ ρ' : Env) (η : TEnv), AtomsOnly ρ ρ' →
    ∀ v, den A ρ η v ↔ den A ρ' η v := by
  induction A with
  | prod A B iha ihb | arr A B iha ihb | or A B iha ihb =>
    simp only [Ty.noSing, Bool.and_eq_true] at hA
    intro ρ ρ' η h v; simp only [den, iha hA.1 ρ ρ' η h, ihb hA.2 ρ ρ' η h]
  | big A B iha ihb =>
    simp only [Ty.noSing, Bool.and_eq_true] at hA
    intro ρ ρ' η h v; simp only [den, iha hA.1 ρ ρ' η h, ihb hA.2 _ _ η (h.cons _)]
  | not A ih => simp only [Ty.noSing] at hA; intro ρ ρ' η h v; simp only [den, ih hA ρ ρ' η h]
  | mu A ih =>
    simp only [Ty.noSing] at hA
    intro ρ ρ' η h v; simp only [den]
    exact forall_congr' fun X => imp_congr_right fun _ =>
      imp_congr_left (forall_congr' fun w => imp_congr_left (ih hA ρ ρ' _ h w))
  | sing => simp [Ty.noSing] at hA
  | el x =>
    intro ρ ρ' η h v
    simp only [den]
    rcases h x with e | ⟨h₁, h₂⟩
    · rw [e]
    · exact ⟨fun m => (mem_nonset h₁ m).elim, fun m => (mem_nonset h₂ m).elim⟩
  | _ => intros; rfl

/-- **Singletons are necessary.** No type without singletons expresses `x = y`. -/
theorem sing_necessary :
    ¬∃ T : Ty, T.noSing = true ∧ ∀ (ρ : Env) (v : D), den T ρ η₀ v ↔ Ext (ρ 0) (ρ 1) := by
  rintro ⟨T, hT, hdef⟩
  let ρ₁ : Env := .atom "a" ⊳ .atom "a" ⊳ fun _ => default
  let ρ₂ : Env := .atom "a" ⊳ .atom "b" ⊳ fun _ => default
  have h : AtomsOnly ρ₁ ρ₂ := fun i => by
    match i with
    | 0 => exact .inl rfl
    | 1 => exact .inr ⟨id, id⟩
    | _ + 2 => exact .inl rfl
  have h₁ : den T ρ₁ η₀ default := (hdef ρ₁ default).2 (Ext.refl _)
  have h₂ := (hdef ρ₂ default).1 ((den_noSing T hT ρ₁ ρ₂ η₀ h default).1 h₁)
  simp [ρ₂, Ext.atom_iff] at h₂

/-! ## The binder -/

def Ty.noBig : Ty → Bool
  | .prod A B | .arr A B | .or A B => A.noBig && B.noBig
  | .not A | .mu A => A.noBig
  | .big _ _ => false
  | _ => true

/-- Whether an atom `w` belongs to a type, computed from the truth values `b` at `w` of the
type variables. Only singletons and `el` consult the environment. -/
def atomDen (w : D) (ρ : Env) : (Nat → Prop) → Ty → Prop
  | _, .atom a => w = .atom a
  | _, .atoms => ∃ a, w = .atom a
  | b, .or A B => atomDen w ρ b A ∨ atomDen w ρ b B
  | b, .not A => ¬atomDen w ρ b A
  | b, .tvar X => b X
  | b, .mu A => atomDen w ρ (False ⊳ b) A
  | _, .sing x => Ext w (ρ x)
  | _, .el x => Mem w (ρ x)
  | _, .val t => den (.val t) ρ η₀ w
  | _, _ => False

theorem den_atomDen (A : Ty) (hA : A.noBig = true) (c : String) :
    ∀ (ρ : Env) (η : TEnv), (∀ X, Closed (η X)) →
      (den A ρ η (.atom c) ↔ atomDen (.atom c) ρ (fun X => η X (.atom c)) A) := by
  induction A with
  | prod A B => intros; simp [den, atomDen]
  | arr A B => intros; simp [den, atomDen]
  | or A B iha ihb =>
    simp only [Ty.noBig, Bool.and_eq_true] at hA
    intro ρ η hη; simp only [den, atomDen, iha hA.1 ρ η hη, ihb hA.2 ρ η hη]
  | not A ih => simp only [Ty.noBig] at hA; intro ρ η hη; simp only [den, atomDen, ih hA ρ η hη]
  | mu A ih =>
    simp only [Ty.noBig] at hA
    intro ρ η hη
    have key : ∀ X : D → Prop, Closed X →
        (den A ρ (X ⊳ η) (.atom c) ↔ atomDen (.atom c) ρ (X (.atom c) ⊳ fun Y => η Y (.atom c)) A) := by
      intro X hX
      rw [ih hA ρ (X ⊳ η) (closed_tcons hX hη)]
      have : (fun Y => (X ⊳ η) Y (.atom c)) = X (.atom c) ⊳ fun Y => η Y (.atom c) := by
        funext Y; cases Y <;> rfl
      rw [this]
    simp only [den, atomDen]
    constructor
    · intro h
      apply Classical.byContradiction
      intro hf
      -- The complement of the class of the atom is a prefixpoint.
      have hX : Closed fun u => ¬Ext u (.atom c) := fun u w hu e h' => hu (e.trans h')
      have := h (fun u => ¬Ext u (.atom c)) hX fun u hu e => by
        have hu' := den_closed A ρ _ (closed_tcons hX hη) u _ hu e
        rw [key _ hX] at hu'
        have : (¬Ext (D.atom c) (D.atom c)) = False := propext ⟨fun h => h (Ext.refl _), False.elim⟩
        rw [this] at hu'
        exact hf hu'
      exact this (Ext.refl _)
    · intro h X hX hpre
      apply Classical.byContradiction
      intro hn
      apply hn
      refine hpre _ ((key X hX).2 ?_)
      have : X (.atom c) = False := propext ⟨hn, False.elim⟩
      rw [this]; exact h
  | big => simp [Ty.noBig] at hA
  | atom a => intros; rfl
  | atoms => intros; rfl
  | num n => intros; simp [den, atomDen]
  | ints => intros; simp [den, atomDen]
  | empty => intros; rfl
  | tvar X => intros; rfl
  | sing x => intros; rfl
  | univ n => intros; simp [den, atomDen, IsSet]
  | el x => intros; rfl
  | val t => intros; rfl

theorem atomDen_env (A : Ty) (hA : A.noBig = true) (w : D) (ρ ρ' : Env)
    (h : ∀ x, (Ext w (ρ x) ↔ Ext w (ρ' x)) ∧ (Mem w (ρ x) ↔ Mem w (ρ' x))) :
    ∀ b, atomDen w ρ b A ↔ atomDen w ρ' b A := by
  induction A with
  | or A B iha ihb =>
    simp only [Ty.noBig, Bool.and_eq_true] at hA
    intro b; simp only [atomDen, iha hA.1, ihb hA.2]
  | not A ih => simp only [Ty.noBig] at hA; intro b; simp only [atomDen, ih hA]
  | mu A ih => simp only [Ty.noBig] at hA; intro b; simp only [atomDen, ih hA]
  | sing x => intro b; exact (h x).1
  | el x => intro b; exact (h x).2
  | _ => intro b; rfl

def noMembers : D := .set Empty Empty.elim

/-- **The binder is necessary.** No type without `⋃` expresses "the set `x` has a member". -/
theorem big_necessary :
    ¬∃ T : Ty, T.noBig = true ∧ ∀ (ρ : Env) (v : D), den T ρ η₀ v ↔ ∃ m, Mem m (ρ 0) := by
  rintro ⟨T, hT, hdef⟩
  let ρ₁ : Env := noMembers ⊳ fun _ => default
  let ρ₂ : Env := .set Unit (fun _ => .atom "a") ⊳ fun _ => default
  have hw : ∀ x, (Ext (.atom "w") (ρ₁ x) ↔ Ext (.atom "w") (ρ₂ x)) ∧
      (Mem (.atom "w") (ρ₁ x) ↔ Mem (.atom "w") (ρ₂ x)) := by
    intro x
    match x with
    | 0 =>
      show (Ext (.atom "w") noMembers ↔ Ext (.atom "w") (.set Unit fun _ => .atom "a")) ∧
        (Mem (.atom "w") noMembers ↔ Mem (.atom "w") (.set Unit fun _ => .atom "a"))
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun ⟨a, _⟩ => (nomatch a), fun ⟨_, e⟩ => ?_⟩⟩
      · cases Ext.atom_iff.1 e
      · cases Ext.atom_iff.1 e
      · simp [Ext.atom_iff] at e
    | _ + 1 => exact ⟨Iff.rfl, Iff.rfl⟩
  have e := (den_atomDen T hT "w" ρ₁ η₀ η₀_closed).trans
    ((atomDen_env T hT _ ρ₁ ρ₂ hw _).trans (den_atomDen T hT "w" ρ₂ η₀ η₀_closed).symm)
  have h₂ : den T ρ₂ η₀ (.atom "w") := (hdef ρ₂ _).2 ⟨.atom "a", (), Ext.refl _⟩
  obtain ⟨m, hm⟩ := (hdef ρ₁ _).1 (e.2 h₂)
  obtain ⟨a, _⟩ := hm
  exact nomatch a

/-! ## `univ` is definable -/

/-- Values of rank `n`, and sets of level `n`, without the `univ` former. -/
def rankDef : Nat → Ty
  | 0 => .mu (.or .atoms (.or .ints (.or (.prod (.tvar 0) (.tvar 0)) (.arr .empty .any))))
  | n + 1 => .mu (.or .atoms (.or .ints (.or (.prod (.tvar 0) (.tvar 0))
      (.or (.arr .empty .any) (.big .sets (.and (.sing 0) (.le (.el 0) (rankDef n))))))))

def univDef (n : Nat) : Ty := .big .sets (.and (.sing 0) (.le (.el 0) (rankDef n)))

theorem rankDef_rename (n : Nat) : ∀ r, (rankDef n).rename r = rankDef n := by
  induction n with
  | zero => intro r; rfl
  | succ n ih => intro r; simp only [rankDef, Ty.rename, Ty.and, Ty.le, Ty.ne, Ty.diff, Ty.any, ih]; rfl

theorem rankDef_trename (n : Nat) : ∀ r, (rankDef n).trename r = rankDef n := by
  induction n with
  | zero => intro r; rfl
  | succ n ih => intro r; simp only [rankDef, Ty.trename, Ty.and, Ty.le, Ty.ne, Ty.diff, Ty.any, ih]; rfl

theorem den_univDef_iff (n : Nat) (hr : ∀ (ρ : Env) (η : TEnv) v, den (rankDef n) ρ η v ↔ Rk v n)
    (ρ : Env) (η : TEnv) (v : D) : den (univDef n) ρ η v ↔ IsSet v ∧ Rk v (n + 1) := by
  simp only [univDef, den, den_and, den_le, den_sets]
  constructor
  · rintro ⟨u, hu, e, hsub⟩
    have hs : IsSet v := hu.ext (show Ext v u from e).symm
    refine ⟨hs, Rk.ext (show Ext v u from e).symm ?_⟩
    cases u with
    | set α f => exact fun a => (hr _ _ _).1 (hsub (f a) ⟨a, Ext.refl _⟩)
    | _ => exact hu.elim
  · rintro ⟨hs, hrk⟩
    refine ⟨v, hs, Ext.refl _, fun m hm => (hr _ _ _).2 ?_⟩
    cases v with
    | set α f => obtain ⟨a, e⟩ := hm; exact (hrk a).ext e.symm
    | _ => exact hs.elim

theorem den_rankDef : ∀ (n : Nat) (ρ : Env) (η : TEnv) (v : D), den (rankDef n) ρ η v ↔ Rk v n
  | 0, ρ, η, v => by
    have := den_rank ρ η 0 v; simp only [Ty.rank] at this; exact this
  | n + 1, ρ, η, v => by
    have ih := den_rankDef n
    have hRk : Closed fun v => Rk v (n + 1) := fun _ _ h e => h.ext e
    have hU : ∀ (ρ : Env) (η : TEnv) w,
        den (.big .sets (.and (.sing 0) (.le (.el 0) (rankDef n)))) ρ η w ↔ IsSet w ∧ Rk w (n + 1) :=
      den_univDef_iff n ih
    simp only [rankDef, den, cons_zero]
    constructor
    · intro h
      refine h _ hRk fun w hw => ?_
      rcases hw with ⟨a, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨⟨σ, b, rfl⟩, -⟩ | hw
      · trivial
      · trivial
      · exact ⟨ha, hb⟩
      · trivial
      · exact ((hU _ _ w).1 hw).2
    · intro h X _ hpre
      induction v with
      | atom a => exact hpre _ (.inl ⟨a, rfl⟩)
      | int k => exact hpre _ (.inr (.inl ⟨k, rfl⟩))
      | pair a b iha ihb => exact hpre _ (.inr (.inr (.inl ⟨a, b, rfl, iha h.1, ihb h.2⟩)))
      | clo σ b => exact hpre _ (.inr (.inr (.inr (.inl ⟨⟨σ, b, rfl⟩, fun _ h => h.elim⟩))))
      | set α f => exact hpre _ (.inr (.inr (.inr (.inr ((hU _ _ _).2 ⟨trivial, h⟩)))))

/-- **`univ` is definable** from singletons, the binder and `el`. -/
theorem den_univDef (n : Nat) (ρ : Env) (η : TEnv) (v : D) : den (univDef n) ρ η v ↔ den (.univ n) ρ η v :=
  (den_univDef_iff n (den_rankDef n) ρ η v).trans Iff.rfl

end STT
