import SetTT.Congruence

/-!
# Semantics of types

A type denotes a set of values, given an environment `ρ` for its free term variables and an
environment `η` for its free recursive type variables. Subtyping will be the inclusion of these
sets: this is semantic subtyping, with values as the domain of interpretation.

* Boolean connectives are the set operations, over all values.
* `prod A B` holds the pairs of values of `A` and of `B`.
* `arr A B` holds the closures that, applied to any value `u` of `A`, terminate with a value of
  `B` where the bound variable is `u`. Like Castagna's interpretation, it says nothing of the
  arguments outside `A`, so `arr empty any` holds every closure.
* `mu A` is the unique fixpoint of `X ↦ A`, which exists as `X` is guarded by products in `A`:
  whether a value belongs to `A` depends on `X` only at smaller values. We define it by
  iterating `size v + 1` times, starting from the empty set, and prove it is a fixpoint.
* `all A B` and `ex A B` are the intersection and union of `B` over the values of `A`.
* `eq`, `lt` are propositions: they denote all values when they hold and none otherwise.
* `sing a` holds the value of `a`.
-/

namespace SetTT

abbrev TEnv := Nat → Val → Prop

def iter (F : (Val → Prop) → Val → Prop) : Nat → Val → Prop
  | 0 => fun _ => False
  | n + 1 => F (iter F n)

/-! ## Universes

Codes are interpreted by a relation between a code and the set of values it denotes. It is
inductive, so that the interpretation of `Π x : A. F x` may quantify over the codes that `F`
computes, and it is indexed by a universe level: the code of `U k` is only interpreted at
levels above `k`, where it denotes the codes interpreted at level `k`. Type variables of
recursive codes are interpreted by an environment where free variables have no meaning, so
that the codes of a universe are closed. -/

abbrev TEnvO := Nat → Option (Val → Prop)

/-- The type environment of closed codes. -/
def ηo : TEnvO := fun _ => none

/-- Sets of values closed under extensional equality: the sets types denote. -/
def Closed (X : Val → Prop) : Prop := ∀ v w, X v → Ext v w → X w

/-- Forcing a thunk: the codes of propositions about terms hold their terms as functions, so that
building the code does not evaluate them. -/
def force (A w : Val) : Prop := Eval (.app A.tm (.atom "_")) w

/-- The interpretation of codes at level `j`, given the interpretations `L k` of lower levels. -/
inductive InterpAt (L : Nat → Val → (Val → Prop) → Prop) (j : Nat) : TEnvO → Val → (Val → Prop) → Prop where
  | univ {η A B} (k : Nat) : k < j → InterpAt L j η (.code (.univ k) A B) (fun c => ∃ S, L k c S)
  | any {η A B} : InterpAt L j η (.code .any A B) (fun _ => True)
  | empty {η A B} : InterpAt L j η (.code .empty A B) (fun _ => False)
  | atom {η A B} (a : String) : InterpAt L j η (.code (.atom a) A B) (fun v => v = .atom a)
  | atoms {η A B} : InterpAt L j η (.code .atoms A B) (fun v => ∃ a, v = .atom a)
  | int {η A B} : InterpAt L j η (.code .int A B) (fun v => ∃ n, v = .int n)
  | prod {η A B SA SB} : InterpAt L j η A SA → InterpAt L j η B SB →
      InterpAt L j η (.code .prod A B) (fun v => ∃ v₁ v₂, v = .pair v₁ v₂ ∧ SA v₁ ∧ SB v₂)
  | or {η A B SA SB} : InterpAt L j η A SA → InterpAt L j η B SB →
      InterpAt L j η (.code .or A B) (fun v => SA v ∨ SB v)
  | and {η A B SA SB} : InterpAt L j η A SA → InterpAt L j η B SB →
      InterpAt L j η (.code .and A B) (fun v => SA v ∧ SB v)
  | not {η A B SA} : InterpAt L j η A SA → InterpAt L j η (.code .not A B) (fun v => ¬ SA v)
  | arr {η A F SA} (C : Val → Val) (SB : Val → Val → Prop) : InterpAt L j η A SA →
      (∀ u, SA u → Eval (.app F.tm u.tm) (C u)) → (∀ u, SA u → InterpAt L j η (C u) (SB u)) →
      InterpAt L j η (.code .arr A F)
        (fun v => ∃ b, v = .clo b ∧ ∀ u, SA u → ∃ w, Eval (b.inst2 (.clo b) u) w ∧ SB u w)
  | all {η A F SA} (C : Val → Val) (SB : Val → Val → Prop) : InterpAt L j η A SA →
      (∀ u, SA u → Eval (.app F.tm u.tm) (C u)) → (∀ u, SA u → InterpAt L j η (C u) (SB u)) →
      InterpAt L j η (.code .all A F) (fun v => ∀ u, SA u → SB u v)
  | ex {η A F SA} (C : Val → Val) (SB : Val → Val → Prop) : InterpAt L j η A SA →
      (∀ u, SA u → Eval (.app F.tm u.tm) (C u)) → (∀ u, SA u → InterpAt L j η (C u) (SB u)) →
      InterpAt L j η (.code .ex A F) (fun v => ∃ u, SA u ∧ SB u v)
  | eq {η A B} : InterpAt L j η (.code .eq A B) (fun _ => ∃ w w', force A w ∧ force B w' ∧ Ext w w')
  | lt {η A B} : InterpAt L j η (.code .lt A B) (fun _ => ∃ u w, force A u ∧ force B w ∧ u.size < w.size)
  | sing {η A B} : InterpAt L j η (.code .sing A B) (fun v => ∃ w, force A w ∧ Ext v w)
  | tvar {η A B} (n : Nat) (X : Val → Prop) : η n = some X → InterpAt L j η (.code (.tvar n) A B) X
  | mu {η A B} (F : (Val → Prop) → Val → Prop) : (∀ X, InterpAt L j (some X ⊳ η) A (F X)) →
      InterpAt L j η (.code .mu A B) (fun v => iter F (v.size + 1) v)
  | lfp {η A B} (F : (Val → Prop) → Val → Prop) : (∀ X, InterpAt L j (some X ⊳ η) A (F X)) →
      InterpAt L j η (.code .lfp A B) (fun v => ∀ X : Val → Prop, Closed X → (∀ w, F X w → X w) → X v)
  | univV {η B} (k : Nat) : k < j → InterpAt L j η (.code .univV (.int k) B) (fun c => ∃ S, L k c S)

/-- The interpretations of the levels below `j`. -/
def levels : Nat → Nat → Val → (Val → Prop) → Prop
  | 0 => fun _ _ _ => False
  | j + 1 => fun k => if k < j then levels j k else if k = j then InterpAt (levels j) j ηo else fun _ _ => False

/-- The interpretation of the codes of level `j`. -/
def Interp (j : Nat) : Val → (Val → Prop) → Prop := InterpAt (levels j) j ηo

theorem levels_lt : ∀ {j k : Nat}, k < j → levels j k = Interp k
  | j + 1, k, h => by
    simp only [levels]
    split
    · exact levels_lt (by assumption)
    · have : k = j := by omega
      subst this
      simp [Interp]

/-- Interpretations at any two levels agree: a code means one set. -/
theorem InterpAt.det {L L' : Nat → Val → (Val → Prop) → Prop} {j j' : Nat}
    (hL : ∀ k, k < j → k < j' → L k = L' k) {η : TEnvO} {c : Val} {S : Val → Prop}
    (h : InterpAt L j η c S) : ∀ {S'}, InterpAt L' j' η c S' → S = S' := by
  induction h with
  | univ k hk =>
    intro S' h'
    cases h' with
    | univ _ hk' => rw [hL k hk hk']
  | univV k hk =>
    intro S' h'
    cases h' with
    | univV _ hk' => rw [hL k hk hk']
  | lfp F _ ih =>
    intro S' h'
    cases h' with
    | lfp F' h' =>
      have : F = F' := funext fun X => ih X (h' X)
      rw [this]
  | any => intro S' h'; cases h'; rfl
  | empty => intro S' h'; cases h'; rfl
  | atom => intro S' h'; cases h'; rfl
  | atoms => intro S' h'; cases h'; rfl
  | int => intro S' h'; cases h'; rfl
  | eq => intro S' h'; cases h'; rfl
  | lt => intro S' h'; cases h'; rfl
  | sing => intro S' h'; cases h'; rfl
  | prod _ _ iha ihb => intro S' h'; cases h' with | prod ha hb => rw [iha ha, ihb hb]
  | or _ _ iha ihb => intro S' h'; cases h' with | or ha hb => rw [iha ha, ihb hb]
  | and _ _ iha ihb => intro S' h'; cases h' with | and ha hb => rw [iha ha, ihb hb]
  | not _ iha => intro S' h'; cases h' with | not ha => rw [iha ha]
  | tvar n X hX => intro S' h'; cases h' with | tvar _ _ hX' => rw [hX] at hX'; cases hX'; rfl
  | mu F _ ih =>
    intro S' h'
    cases h' with
    | mu F' h' =>
      have : F = F' := funext fun X => ih X (h' X)
      rw [this]
  | arr C SB _ he _ iha ihb =>
    intro S' h'
    cases h' with
    | arr C' SB' ha' he' hb' =>
      have hA := iha ha'
      subst hA
      have hB : ∀ u, _ → SB u = SB' u := fun u hu => by
        have e := (he u hu).det (he' u hu)
        exact ihb u hu (e ▸ hb' u hu)
      funext v
      apply propext
      constructor
      · rintro ⟨b, rfl, h⟩; exact ⟨b, rfl, fun u hu => by rw [← hB u hu]; exact h u hu⟩
      · rintro ⟨b, rfl, h⟩; exact ⟨b, rfl, fun u hu => by rw [hB u hu]; exact h u hu⟩
  | all C SB _ he _ iha ihb =>
    intro S' h'
    cases h' with
    | all C' SB' ha' he' hb' =>
      have hA := iha ha'
      subst hA
      have hB : ∀ u, _ → SB u = SB' u := fun u hu => by
        have e := (he u hu).det (he' u hu)
        exact ihb u hu (e ▸ hb' u hu)
      funext v
      apply propext
      constructor
      · intro h u hu; rw [← hB u hu]; exact h u hu
      · intro h u hu; rw [hB u hu]; exact h u hu
  | ex C SB _ he _ iha ihb =>
    intro S' h'
    cases h' with
    | ex C' SB' ha' he' hb' =>
      have hA := iha ha'
      subst hA
      have hB : ∀ u, _ → SB u = SB' u := fun u hu => by
        have e := (he u hu).det (he' u hu)
        exact ihb u hu (e ▸ hb' u hu)
      funext v
      apply propext
      constructor
      · rintro ⟨u, hu, h⟩; exact ⟨u, hu, by rw [← hB u hu]; exact h⟩
      · rintro ⟨u, hu, h⟩; exact ⟨u, hu, by rw [hB u hu]; exact h⟩

/-- Only codes are interpreted. -/
theorem InterpAt.code {L : Nat → Val → (Val → Prop) → Prop} {j : Nat} {η : TEnvO} {c : Val} {S : Val → Prop}
    (h : InterpAt L j η c S) : ∃ f A B, c = .code f A B := by
  cases h <;> exact ⟨_, _, _, rfl⟩

theorem Interp.det {j j' : Nat} {c : Val} {S S' : Val → Prop} (h : Interp j c S) (h' : Interp j' c S') : S = S' :=
  InterpAt.det (L := levels j) (L' := levels j') (fun _ hk hk' => by rw [levels_lt hk, levels_lt hk']) h h'

/-- Interpretations survive raising the level. -/
theorem InterpAt.mono {L L' : Nat → Val → (Val → Prop) → Prop} {j j' : Nat} (hj : j ≤ j')
    (hL : ∀ k, k < j → L k = L' k) {η : TEnvO} {c : Val} {S : Val → Prop}
    (h : InterpAt L j η c S) : InterpAt L' j' η c S := by
  induction h with
  | univ k hk => rw [hL k hk]; exact .univ k (by omega)
  | any => exact .any
  | empty => exact .empty
  | atom a => exact .atom a
  | atoms => exact .atoms
  | int => exact .int
  | eq => exact .eq
  | lt => exact .lt
  | sing => exact .sing
  | prod _ _ iha ihb => exact .prod iha ihb
  | or _ _ iha ihb => exact .or iha ihb
  | and _ _ iha ihb => exact .and iha ihb
  | not _ iha => exact .not iha
  | tvar n X hX => exact .tvar n X hX
  | mu F _ ih => exact .mu F ih
  | lfp F _ ih => exact .lfp F ih
  | univV k hk => rw [hL k hk]; exact .univV k (by omega)
  | arr C SB _ he _ iha ihb => exact .arr C SB iha he ihb
  | all C SB _ he _ iha ihb => exact .all C SB iha he ihb
  | ex C SB _ he _ iha ihb => exact .ex C SB iha he ihb

theorem Interp.mono {j j' : Nat} (hj : j ≤ j') {c : Val} {S : Val → Prop} (h : Interp j c S) : Interp j' c S :=
  InterpAt.mono (L := levels j) (L' := levels j') hj (fun _ hk => by rw [levels_lt hk, levels_lt (by omega)]) h

def den : Ty → Env → TEnv → Val → Prop
  | .any, _, _, _ => True
  | .empty, _, _, _ => False
  | .atom a, _, _, v => v = .atom a
  | .atoms, _, _, v => ∃ a, v = .atom a
  | .int, _, _, v => ∃ n, v = .int n
  | .prod A B, ρ, η, v => ∃ v₁ v₂, v = .pair v₁ v₂ ∧ den A ρ η v₁ ∧ den B ρ η v₂
  | .arr A B, ρ, η, v =>
    ∃ b, v = .clo b ∧ ∀ u, den A ρ η u → ∃ w, Eval (b.inst2 (.clo b) u) w ∧ den B (u ⊳ ρ) η w
  | .or A B, ρ, η, v => den A ρ η v ∨ den B ρ η v
  | .and A B, ρ, η, v => den A ρ η v ∧ den B ρ η v
  | .not A, ρ, η, v => ¬ den A ρ η v
  | .tvar n, _, η, v => η n v
  | .mu A, ρ, η, v => iter (fun X => den A ρ (X ⊳ η)) (v.size + 1) v
  | .all A B, ρ, η, v => ∀ u, den A ρ η u → den B (u ⊳ ρ) η v
  | .ex A B, ρ, η, v => ∃ u, den A ρ η u ∧ den B (u ⊳ ρ) η v
  | .eq a b, ρ, _, _ => ∃ v w, Eval (a.close ρ) v ∧ Eval (b.close ρ) w ∧ Ext v w
  | .lt a b, ρ, _, _ => ∃ u w, Eval (a.close ρ) u ∧ Eval (b.close ρ) w ∧ u.size < w.size
  | .sing a, ρ, _, v => ∃ w, Eval (a.close ρ) w ∧ Ext v w
  | .univ j, _, _, c => ∃ S, Interp j c S
  | .el a, ρ, _, v => ∃ c S j, Eval (a.close ρ) c ∧ Interp j c S ∧ S v
  | .lfp A, ρ, η, v => ∀ X : Val → Prop, Closed X → (∀ w, den A ρ (X ⊳ η) w → X w) → X v
  | .allT A, ρ, η, v => ∀ X : Val → Prop, Closed X → den A ρ (X ⊳ η) v
  | .exT A, ρ, η, v => ∃ X : Val → Prop, Closed X ∧ den A ρ (X ⊳ η) v
  | .univL a, ρ, _, c => ∃ k : Nat, Eval (a.close ρ) (.int k) ∧ ∃ S, Interp k c S
  | .holds a, ρ, _, _ => ∃ c S j, Eval (a.close ρ) c ∧ Interp j c S ∧ ∃ w, S w
  | .ext a b, ρ, _, _ => ∃ v w, Eval (a.close ρ) v ∧ Eval (b.close ρ) w ∧ Ext v w

/-- The type environment of closed types. -/
def η₀ : TEnv := fun _ _ => False

/-! ## Occurrences of term variables in types -/

namespace Ty

def occ (i : Nat) : Ty → Bool
  | .prod A B | .or A B | .and A B => A.occ i || B.occ i
  | .arr A B | .all A B | .ex A B => A.occ i || B.occ (i + 1)
  | .not A | .mu A | .lfp A | .allT A | .exT A => A.occ i
  | .eq a b | .lt a b | .ext a b => a.occ i || b.occ i
  | .sing a | .el a | .univL a | .holds a => a.occ i
  | _ => false

def fo (i : Nat) : Ty → Bool
  | .prod A B | .or A B | .and A B => A.fo i && B.fo i
  | .arr A B | .all A B | .ex A B => A.fo i && B.fo (i + 1)
  | .not A | .mu A | .lfp A | .allT A | .exT A => A.fo i
  | .eq a b | .lt a b | .ext a b => a.fo i && b.fo i
  | .sing a | .el a | .univL a | .holds a => a.fo i
  | _ => true

end Ty

/-! ## Substitution -/

/-- The condition under which `σ`, closed by `ρ`, may stand for the values `ρ'` in `A`. -/
def SubstOK (A : Ty) (σ : Nat → Tm) (ρ ρ' : Env) : Prop :=
  ∀ i, A.occ i → (σ i).close ρ = (ρ' i).tm ∨ (A.fo i ∧ Eval ((σ i).close ρ) (ρ' i))

theorem tm_equiv_of_substOK {t : Tm} {σ : Nat → Tm} {ρ ρ' : Env}
    (h : ∀ i, t.occ i → (σ i).close ρ = (ρ' i).tm ∨ (t.fo i ∧ Eval ((σ i).close ρ) (ρ' i))) :
    Equiv ((t.subst σ).close ρ) (t.close ρ') := by
  rw [Tm.close_subst, Tm.close]
  apply Tm.subst_equiv
  intro i hi
  rcases h i hi with h | h
  · exact .inl h
  · exact .inr ⟨h.1, Equiv.of_eval h.2⟩

theorem SubstOK.up {B : Ty} {σ : Nat → Tm} {ρ ρ' : Env} (u : Val)
    (h : ∀ i, B.occ (i + 1) → (σ i).close ρ = (ρ' i).tm ∨ (B.fo (i + 1) ∧ Eval ((σ i).close ρ) (ρ' i))) :
    SubstOK B (ups σ) (u ⊳ ρ) (u ⊳ ρ') := by
  intro i hi
  cases i with
  | zero => left; simp [ups, Tm.close, Tm.subst]
  | succ i =>
    simp only [ups, scons_succ, Tm.close_shift]
    exact h i hi

theorem den_subst (A : Ty) : ∀ (σ : Nat → Tm) (ρ ρ' : Env) (η : TEnv), SubstOK A σ ρ ρ' →
    ∀ v, (den (A.subst σ) ρ η v ↔ den A ρ' η v) := by
  induction A with
  | any | empty | atom | atoms | int | tvar | univ => intro σ ρ ρ' η _ v; exact Iff.rfl
  | prod A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    have hb := ihb σ ρ ρ' η fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha, hb]
  | or A B iha ihb | and A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    have hb := ihb σ ρ ρ' η fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha, hb]
  | not A ih =>
    intro σ ρ ρ' η h v
    simp only [Ty.subst, den, ih σ ρ ρ' η h]
  | mu A ih | lfp A ih | allT A ih | exT A ih =>
    intro σ ρ ρ' η h v
    have hp : ∀ X w, den (A.subst σ) ρ (X ⊳ η) w ↔ den A ρ' (X ⊳ η) w := fun X w => ih σ ρ ρ' _ h w
    have : (fun X => den (A.subst σ) ρ (X ⊳ η)) = (fun X => den A ρ' (X ⊳ η)) :=
      funext fun X => funext fun w => propext (hp X w)
    simp only [Ty.subst, den, this, hp]
  | arr A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    have hb : ∀ u, SubstOK B (ups σ) (u ⊳ ρ) (u ⊳ ρ') := fun u => SubstOK.up u fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha]
    constructor
    · rintro ⟨b, rfl, hf⟩
      exact ⟨b, rfl, fun u hu => let ⟨w, ev, hw⟩ := hf u hu; ⟨w, ev, (ihb _ _ _ η (hb u) w).mp hw⟩⟩
    · rintro ⟨b, rfl, hf⟩
      exact ⟨b, rfl, fun u hu => let ⟨w, ev, hw⟩ := hf u hu; ⟨w, ev, (ihb _ _ _ η (hb u) w).mpr hw⟩⟩
  | all A B iha ihb | ex A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    have hb : ∀ u, SubstOK B (ups σ) (u ⊳ ρ) (u ⊳ ρ') := fun u => SubstOK.up u fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha, fun u => ihb _ _ _ η (hb u) v]
  | eq a b | lt a b | ext a b =>
    intro σ ρ ρ' η h v
    have ha := tm_equiv_of_substOK (t := a) (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    have hb := tm_equiv_of_substOK (t := b) (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha _, hb _]
  | sing a =>
    intro σ ρ ρ' η h v
    have ha := tm_equiv_of_substOK (t := a) (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha _]
  | el a =>
    intro σ ρ ρ' η h v
    have ha := tm_equiv_of_substOK (t := a) (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha _]
  | univL a =>
    intro σ ρ ρ' η h v
    have ha := tm_equiv_of_substOK (t := a) (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha _]
  | holds a =>
    intro σ ρ ρ' η h v
    have ha := tm_equiv_of_substOK (t := a) (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => by
      rcases h i (by simp [Ty.occ, hi]) with h | h
      · exact .inl h
      · exact .inr ⟨by simp_all [Ty.fo], h.2⟩
    simp only [Ty.subst, den, ha _]

theorem den_rename (A : Ty) (r : Nat → Nat) (ρ : Env) (η : TEnv) (v : Val) :
    den (A.rename r) ρ η v ↔ den A (fun i => ρ (r i)) η v := by
  rw [Ty.rename_eq_subst]
  exact den_subst A _ ρ _ η (fun i _ => .inl (by simp [Tm.close, Tm.subst])) v

@[simp] theorem den_shift (A : Ty) (u : Val) (ρ : Env) (η : TEnv) (v : Val) :
    den A.shift (u ⊳ ρ) η v ↔ den A ρ η v := by
  rw [Ty.shift, den_rename]; rfl

/-- Instantiating a binder with a term that evaluates to `u` is binding `u`, when the variable
occurs only in first-order positions. -/
theorem den_inst {B : Ty} {a : Tm} {ρ : Env} {u : Val} (ha : Eval (a.close ρ) u) (hfo : B.fo 0)
    (η : TEnv) (v : Val) : den (B.inst a) ρ η v ↔ den B (u ⊳ ρ) η v := by
  apply den_subst
  intro i hi
  cases i with
  | zero => exact .inr ⟨hfo, by simpa using ha⟩
  | succ i => left; simp [Tm.close, Tm.subst]

/-- Instantiating a binder with a variable is binding its value: no condition needed. -/
theorem den_inst_var {B : Ty} {j : Nat} {ρ : Env} (η : TEnv) (v : Val) :
    den (B.inst (.var j)) ρ η v ↔ den B (ρ j ⊳ ρ) η v := by
  apply den_subst
  intro i _
  cases i with
  | zero => left; rfl
  | succ i => left; simp [Tm.close, Tm.subst]

/-! ## Runtime tests as types -/

def Test.ty : Test → Ty
  | .any => .any
  | .atom a => .atom a
  | .atoms => .atoms
  | .int => .int
  | .prod s t => .prod s.ty t.ty
  | .fn => .arr .empty .any
  | .or s t => .or s.ty t.ty
  | .and s t => .and s.ty t.ty
  | .not t => .not t.ty

theorem Test.den_ty (t : Test) : ∀ (ρ : Env) (η : TEnv) (v : Val), den t.ty ρ η v ↔ t.check v = true := by
  induction t with
  | any => intro ρ η v; simp [ty, den, check]
  | atom a =>
    intro ρ η v
    cases v <;> simp [ty, den, check]
    exact eq_comm
  | atoms => intro ρ η v; cases v <;> simp [ty, den, check]
  | int => intro ρ η v; cases v <;> simp [ty, den, check]
  | fn => intro ρ η v; cases v <;> simp [ty, den, check]
  | prod s t ihs iht =>
    intro ρ η v
    cases v <;> simp [ty, den, check, ihs, iht]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h₁, h₂⟩; exact ⟨h₁, h₂⟩
    · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, h.1, h.2⟩
  | or s t ihs iht => intro ρ η v; simp [ty, den, check, ihs, iht]
  | and s t ihs iht => intro ρ η v; simp [ty, den, check, ihs, iht]
  | not t ih => intro ρ η v; simp [ty, den, check, ih]

/-! ## Recursive types

`tclosed k A` holds when the type variables of `A` are below `k`; `guarded k A` when type
variable `k` occurs in `A` only under a product; and `safe A` when recursive types are guarded
and type variables do not occur under arrows or in the domains of quantifiers, whose meaning
quantifies over values of any size. -/

namespace Ty

def tclosed (k : Nat) : Ty → Bool
  | .tvar n => n < k
  | .prod A B | .or A B | .and A B | .arr A B | .all A B | .ex A B => A.tclosed k && B.tclosed k
  | .not A => A.tclosed k
  | .mu A | .lfp A | .allT A | .exT A => A.tclosed (k + 1)
  | _ => true

def guarded (k : Nat) : Ty → Bool
  | .tvar n => n != k
  | .or A B | .and A B => A.guarded k && B.guarded k
  | .not A => A.guarded k
  | .mu A => A.guarded (k + 1)
  | .all _ B | .ex _ B => B.guarded k
  | _ => true

def safe : Ty → Bool
  | .prod A B | .or A B | .and A B => A.safe && B.safe
  | .arr A B => A.tclosed 0 && B.tclosed 0 && A.safe && B.safe
  | .all A B | .ex A B => A.tclosed 0 && A.safe && B.safe
  | .not A => A.safe
  | .mu A => A.safe && A.guarded 0
  | .lfp _ | .allT _ | .exT _ => false
  | _ => true

end Ty

theorem den_tclosed (A : Ty) : ∀ (k : Nat) (ρ : Env) (η η' : TEnv), A.tclosed k →
    (∀ j, j < k → η j = η' j) → ∀ v, (den A ρ η v ↔ den A ρ η' v) := by
  induction A with
  | any | empty | atom | atoms | int | eq | lt | sing | univ | el | univL | holds | ext => intro k ρ η η' _ _ v; exact Iff.rfl
  | tvar n => intro k ρ η η' hc h v; simp [Ty.tclosed] at hc; simp [den, h n hc]
  | prod A B iha ihb =>
    intro k ρ η η' hc h v
    simp only [Ty.tclosed, Bool.and_eq_true] at hc
    simp only [den, iha k ρ η η' hc.1 h, ihb k ρ η η' hc.2 h]
  | or A B iha ihb | and A B iha ihb =>
    intro k ρ η η' hc h v
    simp only [Ty.tclosed, Bool.and_eq_true] at hc
    simp only [den, iha k ρ η η' hc.1 h, ihb k ρ η η' hc.2 h]
  | arr A B iha ihb =>
    intro k ρ η η' hc h v
    simp only [Ty.tclosed, Bool.and_eq_true] at hc
    simp only [den, iha k ρ η η' hc.1 h, fun ρ => ihb k ρ η η' hc.2 h]
  | all A B iha ihb | ex A B iha ihb =>
    intro k ρ η η' hc h v
    simp only [Ty.tclosed, Bool.and_eq_true] at hc
    simp only [den, iha k ρ η η' hc.1 h, fun ρ => ihb k ρ η η' hc.2 h]
  | not A ih => intro k ρ η η' hc h v; simp only [den, ih k ρ η η' hc h]
  | mu A ih | lfp A ih | allT A ih | exT A ih =>
    intro k ρ η η' hc h v
    have hp : ∀ X w, den A ρ (X ⊳ η) w ↔ den A ρ (X ⊳ η') w := fun X w => by
      apply ih (k + 1) ρ _ _ hc
      intro j hj
      cases j with
      | zero => rfl
      | succ j => exact h j (by omega)
    have : (fun X => den A ρ (X ⊳ η)) = (fun X => den A ρ (X ⊳ η')) :=
      funext fun X => funext fun w => propext (hp X w)
    simp only [den, this, hp]

/-- Type environments that agree on values up to size `n`. -/
def EnvAgree (n : Nat) (η η' : TEnv) : Prop := ∀ k u, u.size ≤ n → (η k u ↔ η' k u)

theorem EnvAgree.mono {n m : Nat} {η η' : TEnv} (h : EnvAgree n η η') (hm : m ≤ n) : EnvAgree m η η' :=
  fun k u hu => h k u (by omega)

theorem iter_agree {F F' : (Val → Prop) → Val → Prop} {n : Nat}
    (step : ∀ (X X' : Val → Prop) (v : Val), v.size ≤ n → (∀ u, u.size ≤ v.size → (X u ↔ X' u)) →
      (F X v ↔ F' X' v)) :
    ∀ m v, v.size ≤ n → (iter F m v ↔ iter F' m v) := by
  intro m
  induction m with
  | zero => intro v _; exact Iff.rfl
  | succ m ih =>
    intro v hv
    exact step _ _ v hv fun u hu => ih u (by omega)

theorem den_agree (A : Ty) : A.safe → ∀ (ρ : Env) (η η' : TEnv) (v : Val),
    EnvAgree v.size η η' → (den A ρ η v ↔ den A ρ η' v) := by
  induction A with
  | any | empty | atom | atoms | int | eq | lt | sing | univ | el | univL | holds | ext => intro _ ρ η η' v _; exact Iff.rfl
  | tvar n => intro _ ρ η η' v h; exact h n v (Nat.le_refl _)
  | prod A B iha ihb =>
    intro hs ρ η η' v h
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den]
    constructor
    · rintro ⟨v₁, v₂, rfl, h₁, h₂⟩
      exact ⟨v₁, v₂, rfl, (iha hs.1 ρ η η' v₁ (h.mono (by simp [Val.size]; omega))).mp h₁,
        (ihb hs.2 ρ η η' v₂ (h.mono (by simp [Val.size]; omega))).mp h₂⟩
    · rintro ⟨v₁, v₂, rfl, h₁, h₂⟩
      exact ⟨v₁, v₂, rfl, (iha hs.1 ρ η η' v₁ (h.mono (by simp [Val.size]; omega))).mpr h₁,
        (ihb hs.2 ρ η η' v₂ (h.mono (by simp [Val.size]; omega))).mpr h₂⟩
  | or A B iha ihb | and A B iha ihb =>
    intro hs ρ η η' v h
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den, iha hs.1 ρ η η' v h, ihb hs.2 ρ η η' v h]
  | not A ih => intro hs ρ η η' v h; simp only [den, ih hs ρ η η' v h]
  | arr A B =>
    intro hs ρ η η' v _
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den, fun ρ => den_tclosed A 0 ρ η η' hs.1.1.1 (by simp),
      fun ρ => den_tclosed B 0 ρ η η' hs.1.1.2 (by simp)]
  | all A B _ ihb | ex A B _ ihb =>
    intro hs ρ η η' v h
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den, fun ρ => den_tclosed A 0 ρ η η' hs.1.1 (by simp), fun ρ => ihb hs.2 ρ η η' v h]
  | lfp A _ | allT A _ | exT A _ => intro hs; simp [Ty.safe] at hs
  | mu A ih =>
    intro hs ρ η η' v h
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den]
    apply iter_agree (n := v.size) _ _ v (Nat.le_refl _)
    intro X X' w hw hX
    apply ih hs.1
    intro k u hu
    cases k with
    | zero => exact hX u hu
    | succ k => exact h k u (by omega)

/-- If type variables agree up to the size of `v`, except guarded ones that agree only on
smaller values, then `v` belongs to `A` in either environment alike. -/
theorem den_guard (A : Ty) : A.safe → ∀ (G : Nat → Prop) (ρ : Env) (η η' : TEnv) (v : Val),
    (∀ j, G j → A.guarded j) →
    (∀ j u, u.size < v.size → (η j u ↔ η' j u)) →
    (∀ j u, ¬ G j → u.size ≤ v.size → (η j u ↔ η' j u)) →
    (den A ρ η v ↔ den A ρ η' v) := by
  induction A with
  | any | empty | atom | atoms | int | eq | lt | sing | univ | el | univL | holds | ext => intro _ G ρ η η' v _ _ _; exact Iff.rfl
  | tvar n =>
    intro _ G ρ η η' v hg _ hn
    apply hn n v _ (Nat.le_refl _)
    intro hG
    simpa [Ty.guarded] using hg n hG
  | prod A B =>
    intro hs G ρ η η' v _ hlt _
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den]
    have agree : ∀ w : Val, w.size < v.size → EnvAgree w.size η η' :=
      fun w hw k u hu => hlt k u (by omega)
    constructor
    · rintro ⟨v₁, v₂, rfl, h₁, h₂⟩
      exact ⟨v₁, v₂, rfl, (den_agree A hs.1 ρ η η' v₁ (agree v₁ (by simp [Val.size]; omega))).mp h₁,
        (den_agree B hs.2 ρ η η' v₂ (agree v₂ (by simp [Val.size]; omega))).mp h₂⟩
    · rintro ⟨v₁, v₂, rfl, h₁, h₂⟩
      exact ⟨v₁, v₂, rfl, (den_agree A hs.1 ρ η η' v₁ (agree v₁ (by simp [Val.size]; omega))).mpr h₁,
        (den_agree B hs.2 ρ η η' v₂ (agree v₂ (by simp [Val.size]; omega))).mpr h₂⟩
  | or A B iha ihb | and A B iha ihb =>
    intro hs G ρ η η' v hg hlt hn
    simp only [Ty.safe, Bool.and_eq_true] at hs
    have ga : ∀ j, G j → A.guarded j := fun j hj => by
      have := hg j hj; simp only [Ty.guarded, Bool.and_eq_true] at this; exact this.1
    have gb : ∀ j, G j → B.guarded j := fun j hj => by
      have := hg j hj; simp only [Ty.guarded, Bool.and_eq_true] at this; exact this.2
    simp only [den, iha hs.1 G ρ η η' v ga hlt hn, ihb hs.2 G ρ η η' v gb hlt hn]
  | not A ih =>
    intro hs G ρ η η' v hg hlt hn
    simp only [den, ih hs G ρ η η' v (fun j hj => by simpa [Ty.guarded] using hg j hj) hlt hn]
  | arr A B =>
    intro hs G ρ η η' v _ _ _
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den, fun ρ => den_tclosed A 0 ρ η η' hs.1.1.1 (by simp),
      fun ρ => den_tclosed B 0 ρ η η' hs.1.1.2 (by simp)]
  | all A B _ ihb | ex A B _ ihb =>
    intro hs G ρ η η' v hg hlt hn
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den, fun ρ => den_tclosed A 0 ρ η η' hs.1.1 (by simp),
      fun ρ => ihb hs.2 G ρ η η' v (fun j hj => by simpa [Ty.guarded] using hg j hj) hlt hn]
  | lfp A _ | allT A _ | exT A _ => intro hs; simp [Ty.safe] at hs
  | mu A ih =>
    intro hs G ρ η η' v hg hlt hn
    simp only [Ty.safe, Bool.and_eq_true] at hs
    simp only [den]
    -- Below `v`, both iterations agree, as all environments agree there.
    have below : ∀ m (w : Val), w.size < v.size →
        (iter (fun X => den A ρ (X ⊳ η)) m w ↔ iter (fun X => den A ρ (X ⊳ η')) m w) := by
      intro m w hw
      apply iter_agree (n := w.size) _ m w (Nat.le_refl _)
      intro X X' w' hw' hX
      apply den_agree A hs.1
      intro k u hu
      cases k with
      | zero => exact hX u hu
      | succ k => exact hlt k u (by omega)
    -- At `v`, the inner variable and the guarded outer ones agree only below.
    simp only [iter]
    apply ih hs.1 (fun j => j = 0 ∨ ∃ j', j = j' + 1 ∧ G j') ρ
    · intro j hj
      rcases hj with rfl | ⟨j', rfl, hj'⟩
      · exact hs.2
      · simpa [Ty.guarded] using hg j' hj'
    · intro j u hu
      cases j with
      | zero => exact below _ u hu
      | succ j => exact hlt j u hu
    · intro j u hj hu
      cases j with
      | zero => exact absurd (.inl rfl) hj
      | succ j => exact hn j u (fun h => hj (.inr ⟨j, rfl, h⟩)) hu

/-- Iterating more than the size of a value decides it once and for all. -/
theorem iter_stable {A : Ty} (hs : A.safe) (hg : A.guarded 0) (ρ : Env) (η : TEnv) :
    ∀ n (v : Val), v.size = n → ∀ m m', n < m → n < m' →
      (iter (fun X => den A ρ (X ⊳ η)) m v ↔ iter (fun X => den A ρ (X ⊳ η)) m' v) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv m m' hm hm'
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    obtain ⟨p', rfl⟩ : ∃ p', m' = p' + 1 := ⟨m' - 1, by omega⟩
    simp only [iter]
    apply den_guard A hs (· = 0) ρ _ _ v (fun j hj => hj ▸ hg)
    · intro j u hu
      cases j with
      | zero => exact ih u.size (by omega) u rfl p p' (by omega) (by omega)
      | succ j => exact Iff.rfl
    · intro j u hj _
      cases j with
      | zero => exact absurd rfl hj
      | succ j => exact Iff.rfl

/-- A recursive type is the fixpoint of its body. -/
theorem den_mu {A : Ty} (hs : A.safe) (hg : A.guarded 0) (ρ : Env) (η : TEnv) (v : Val) :
    den (.mu A) ρ η v ↔ den A ρ (den (.mu A) ρ η ⊳ η) v := by
  show den A ρ (iter (fun X => den A ρ (X ⊳ η)) v.size ⊳ η) v ↔ _
  apply den_guard A hs (· = 0) ρ _ _ v (fun j hj => hj ▸ hg)
  · intro j u hu
    cases j with
    | zero => exact iter_stable hs hg ρ η u.size u rfl _ _ (by omega) (by omega)
    | succ j => exact Iff.rfl
  · intro j u hj _
    cases j with
    | zero => exact absurd rfl hj
    | succ j => exact Iff.rfl

end SetTT
