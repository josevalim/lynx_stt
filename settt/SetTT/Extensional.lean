import SetTT.Semantics

/-!
# Types respect extensional equality

With the congruence of bisimilarity (`ext_subst`), types are sets of values closed under
extensional equality, and their meaning depends on their free variables only up to it. So
substituting a term for a variable is binding its value anywhere in a type, also inside the
bodies of functions: rewriting no longer needs first-order positions.
-/

namespace SetTT

def ClosedEnv (η : TEnv) : Prop := ∀ n, Closed (η n)

theorem closedEnv_η₀ : ClosedEnv η₀ := fun _ _ _ h _ => h

theorem ClosedEnv.cons {X : Val → Prop} {η : TEnv} (hX : Closed X) (hη : ClosedEnv η) : ClosedEnv (X ⊳ η) := by
  intro n; cases n with
  | zero => exact hX
  | succ n => exact hη n

theorem Ext.size : ∀ {v w : Val}, Ext v w → v.size = w.size := by
  intro v
  induction v with
  | atom a => intro w h; rw [Ext.atom h]
  | int a => intro w h; rw [Ext.int h]
  | clo b => intro w h; obtain ⟨b', rfl, _⟩ := Ext.clo h; rfl
  | code f A B => intro w h; obtain ⟨A', B', rfl, _⟩ := Ext.code h; rfl
  | pair v₁ v₂ ih₁ ih₂ =>
    intro w h
    obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := Ext.pair h
    simp [Val.size, ih₁ h₁, ih₂ h₂]

/-! ## Applying bisimilar functions -/

/-- Applying bisimilar values to the same argument gives bisimilar results. -/
theorem ext_app {F F' : Val} (hF : Ext F F') (a : Tm) {r : Val} (h : Eval (.app F.tm a) r) :
    ∃ r', Eval (.app F'.tm a) r' ∧ Ext r r' := by
  have hσ : ExtSub (F.tm ⊳ Tm.var) (F'.tm ⊳ Tm.var) := by
    intro i
    cases i with
    | zero => exact .inr (ExtSub.val_entry hF)
    | succ i => exact .inl ⟨rfl, rfl⟩
  have e : ∀ G : Val, (Tm.app (.var 0) a.shift).subst (G.tm ⊳ Tm.var) = .app G.tm a := by
    intro G
    simp only [Tm.subst, scons_zero, Tm.shift, Tm.subst_rename]
    congr 1
    exact Tm.subst_var a
  have := ext_subst (.app (.var 0) a.shift) hσ (v := r) (by rw [e]; exact h)
  rwa [e] at this

theorem force_ext {A A' : Val} (hA : Ext A A') {w : Val} (h : force A w) : ∃ w', force A' w' ∧ Ext w w' :=
  ext_app hA (.atom "_") h

/-! ## Codes respect extensional equality -/

theorem InterpAt.ext {L : Nat → Val → (Val → Prop) → Prop} {j : Nat} {η : TEnvO} {c : Val} {S : Val → Prop}
    (h : InterpAt L j η c S) : ∀ {c'}, Ext c c' → InterpAt L j η c' S := by
  induction h with
  | univ k hk => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .univ k hk
  | any => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .any
  | empty => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .empty
  | atom a => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .atom a
  | atoms => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .atoms
  | int => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .int
  | tvar n X hX => intro c' e; obtain ⟨_, _, rfl, _⟩ := Ext.code e; exact .tvar n X hX
  | univV k hk =>
    intro c' e
    obtain ⟨A', _, rfl, eA, _⟩ := Ext.code e
    rw [Ext.int eA]; exact .univV k hk
  | eq =>
    rename_i A B
    intro c' e
    obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e
    have : (fun _ : Val => ∃ w w', force A w ∧ force B w' ∧ Ext w w') =
        (fun _ => ∃ w w', force A' w ∧ force B' w' ∧ Ext w w') := by
      funext _; apply propext
      constructor
      · rintro ⟨w, w', fw, fw', hw⟩
        obtain ⟨x, fx, hx⟩ := force_ext eA fw
        obtain ⟨x', fx', hx'⟩ := force_ext eB fw'
        exact ⟨x, x', fx, fx', hx.symm.trans (hw.trans hx')⟩
      · rintro ⟨w, w', fw, fw', hw⟩
        obtain ⟨x, fx, hx⟩ := force_ext eA.symm fw
        obtain ⟨x', fx', hx'⟩ := force_ext eB.symm fw'
        exact ⟨x, x', fx, fx', hx.symm.trans (hw.trans hx')⟩
    rw [this]; exact .eq
  | lt =>
    rename_i A B
    intro c' e
    obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e
    have : (fun _ : Val => ∃ u w, force A u ∧ force B w ∧ u.size < w.size) =
        (fun _ => ∃ u w, force A' u ∧ force B' w ∧ u.size < w.size) := by
      funext _; apply propext
      constructor
      · rintro ⟨u, w, fu, fw, hl⟩
        obtain ⟨x, fx, hx⟩ := force_ext eA fu
        obtain ⟨x', fx', hx'⟩ := force_ext eB fw
        exact ⟨x, x', fx, fx', by rw [← Ext.size hx, ← Ext.size hx']; exact hl⟩
      · rintro ⟨u, w, fu, fw, hl⟩
        obtain ⟨x, fx, hx⟩ := force_ext eA.symm fu
        obtain ⟨x', fx', hx'⟩ := force_ext eB.symm fw
        exact ⟨x, x', fx, fx', by rw [← Ext.size hx, ← Ext.size hx']; exact hl⟩
    rw [this]; exact .lt
  | sing =>
    rename_i A B
    intro c' e
    obtain ⟨A', B', rfl, eA, _⟩ := Ext.code e
    have : (fun v : Val => ∃ w, force A w ∧ Ext v w) = (fun v => ∃ w, force A' w ∧ Ext v w) := by
      funext v; apply propext
      constructor
      · rintro ⟨w, fw, hw⟩
        obtain ⟨x, fx, hx⟩ := force_ext eA fw
        exact ⟨x, fx, hw.trans hx⟩
      · rintro ⟨w, fw, hw⟩
        obtain ⟨x, fx, hx⟩ := force_ext eA.symm fw
        exact ⟨x, fx, hw.trans hx⟩
    rw [this]; exact .sing
  | prod _ _ iha ihb =>
    intro c' e; obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e; exact .prod (iha eA) (ihb eB)
  | or _ _ iha ihb =>
    intro c' e; obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e; exact .or (iha eA) (ihb eB)
  | and _ _ iha ihb =>
    intro c' e; obtain ⟨A', B', rfl, eA, eB⟩ := Ext.code e; exact .and (iha eA) (ihb eB)
  | not _ iha =>
    intro c' e; obtain ⟨A', B', rfl, eA, _⟩ := Ext.code e; exact .not (iha eA)
  | mu F _ ih =>
    intro c' e; obtain ⟨A', B', rfl, eA, _⟩ := Ext.code e; exact .mu F fun X => ih X eA
  | lfp F _ ih =>
    intro c' e; obtain ⟨A', B', rfl, eA, _⟩ := Ext.code e; exact .lfp F fun X => ih X eA
  | @arr η A F SA C SB _ he _ iha ihb =>
    intro c' e
    obtain ⟨A', F', rfl, eA, eF⟩ := Ext.code e
    have hC : ∀ u, ∃ C' : Val, SA u → Eval (.app F'.tm u.tm) C' ∧ Ext (C u) C' := by
      intro u
      by_cases hu : SA u
      · obtain ⟨r', er', hrr⟩ := ext_app eF u.tm (he u hu)
        exact ⟨r', fun _ => ⟨er', hrr⟩⟩
      · exact ⟨.atom "", fun h => absurd h hu⟩
    let C' : Val → Val := fun u => Classical.choose (hC u)
    have hC' : ∀ u, SA u → Eval (.app F'.tm u.tm) (C' u) ∧ Ext (C u) (C' u) :=
      fun u => Classical.choose_spec (hC u)
    exact .arr C' SB (iha eA) (fun u hu => (hC' u hu).1) (fun u hu => ihb u hu (hC' u hu).2)
  | @all η A F SA C SB _ he _ iha ihb =>
    intro c' e
    obtain ⟨A', F', rfl, eA, eF⟩ := Ext.code e
    have hC : ∀ u, ∃ C' : Val, SA u → Eval (.app F'.tm u.tm) C' ∧ Ext (C u) C' := by
      intro u
      by_cases hu : SA u
      · obtain ⟨r', er', hrr⟩ := ext_app eF u.tm (he u hu)
        exact ⟨r', fun _ => ⟨er', hrr⟩⟩
      · exact ⟨.atom "", fun h => absurd h hu⟩
    let C' : Val → Val := fun u => Classical.choose (hC u)
    have hC' : ∀ u, SA u → Eval (.app F'.tm u.tm) (C' u) ∧ Ext (C u) (C' u) :=
      fun u => Classical.choose_spec (hC u)
    exact .all C' SB (iha eA) (fun u hu => (hC' u hu).1) (fun u hu => ihb u hu (hC' u hu).2)
  | @ex η A F SA C SB _ he _ iha ihb =>
    intro c' e
    obtain ⟨A', F', rfl, eA, eF⟩ := Ext.code e
    have hC : ∀ u, ∃ C' : Val, SA u → Eval (.app F'.tm u.tm) C' ∧ Ext (C u) C' := by
      intro u
      by_cases hu : SA u
      · obtain ⟨r', er', hrr⟩ := ext_app eF u.tm (he u hu)
        exact ⟨r', fun _ => ⟨er', hrr⟩⟩
      · exact ⟨.atom "", fun h => absurd h hu⟩
    let C' : Val → Val := fun u => Classical.choose (hC u)
    have hC' : ∀ u, SA u → Eval (.app F'.tm u.tm) (C' u) ∧ Ext (C u) (C' u) :=
      fun u => Classical.choose_spec (hC u)
    exact .ex C' SB (iha eA) (fun u hu => (hC' u hu).1) (fun u hu => ihb u hu (hC' u hu).2)

theorem levels_ext : ∀ (j k : Nat) {c c' : Val} {S : Val → Prop}, levels j k c S → Ext c c' → levels j k c' S
  | 0, _, _, _, _, h, _ => h
  | j + 1, k, c, c', S, h, e => by
    simp only [levels] at h ⊢
    split
    · rename_i hk; simp only [hk, ↓reduceIte] at h; exact levels_ext j k h e
    · rename_i hk; simp only [hk, ↓reduceIte] at h
      split
      · rename_i hk'; simp only [hk', ↓reduceIte] at h; exact InterpAt.ext h e
      · rename_i hk'; simp only [hk', ↓reduceIte] at h

theorem Interp.ext {j : Nat} {c c' : Val} {S : Val → Prop} (h : Interp j c S) (e : Ext c c') : Interp j c' S :=
  InterpAt.ext h e

/-- The sets that codes denote are closed. -/
theorem InterpAt.closed {L : Nat → Val → (Val → Prop) → Prop} {j : Nat} {η : TEnvO} {c : Val} {S : Val → Prop}
    (hL : ∀ k c c' S, L k c S → Ext c c' → L k c' S)
    (h : InterpAt L j η c S) : (∀ n X, η n = some X → Closed X) → Closed S := by
  induction h with
  | univ k _ => intro _ v w ⟨S', hS'⟩ e; exact ⟨S', hL k _ _ _ hS' e⟩
  | univV k _ => intro _ v w ⟨S', hS'⟩ e; exact ⟨S', hL k _ _ _ hS' e⟩
  | any => intro _ _ _ _ _; trivial
  | empty => intro _ _ _ h _; exact h
  | atom a => intro _ v w h e; subst h; exact Ext.atom e
  | atoms => intro _ v w ⟨a, h⟩ e; subst h; exact ⟨a, Ext.atom e⟩
  | int => intro _ v w ⟨a, h⟩ e; subst h; exact ⟨a, Ext.int e⟩
  | eq => intro _ _ _ h _; exact h
  | lt => intro _ _ _ h _; exact h
  | sing => intro _ v w ⟨r, fr, hr⟩ e; exact ⟨r, fr, e.symm.trans hr⟩
  | tvar n X hX => intro hη; exact hη n X hX
  | prod _ _ iha ihb =>
    intro hη v w ⟨v₁, v₂, hv, h₁, h₂⟩ e
    subst hv
    obtain ⟨w₁, w₂, rfl, e₁, e₂⟩ := Ext.pair e
    exact ⟨w₁, w₂, rfl, iha hη _ _ h₁ e₁, ihb hη _ _ h₂ e₂⟩
  | or _ _ iha ihb =>
    intro hη v w h e
    rcases h with h | h
    · exact .inl (iha hη _ _ h e)
    · exact .inr (ihb hη _ _ h e)
  | and _ _ iha ihb => intro hη v w h e; exact ⟨iha hη _ _ h.1 e, ihb hη _ _ h.2 e⟩
  | not _ iha => intro hη v w h e h'; exact h (iha hη _ _ h' e.symm)
  | arr C SB _ he _ _ ihb =>
    intro hη v w ⟨b, hv, hf⟩ e
    subst hv
    obtain ⟨b', rfl, eb⟩ := Ext.clo e
    refine ⟨b', rfl, fun u hu => ?_⟩
    obtain ⟨r, er, hr⟩ := hf u hu
    obtain ⟨r', er', hrr⟩ := eb u r er
    exact ⟨r', er', ihb u hu hη _ _ hr hrr⟩
  | all C SB _ he _ _ ihb => intro hη v w h e u hu; exact ihb u hu hη _ _ (h u hu) e
  | ex C SB _ he _ _ ihb => intro hη v w ⟨u, hu, h⟩ e; exact ⟨u, hu, ihb u hu hη _ _ h e⟩
  | mu F _ ih =>
    intro hη
    have hit : ∀ n, Closed (iter F n) := by
      intro n
      induction n with
      | zero => intro _ _ h _; exact h
      | succ n ihn =>
        apply ih
        intro m X hX
        cases m with
        | zero => cases hX; exact ihn
        | succ m => exact hη m X hX
    intro v w h e
    show iter F (w.size + 1) w
    rw [← Ext.size e]
    exact hit _ v w h e
  | lfp F _ _ => intro _ v w h e X hX hpre; exact hX v w (h X hX hpre) e

theorem Interp.closed {j : Nat} {c : Val} {S : Val → Prop} (h : Interp j c S) : Closed S :=
  InterpAt.closed (L := levels j) (fun k _ _ _ h e => levels_ext j k h e) h (by intro n X hX; simp [ηo] at hX)

/-! ## Types are closed -/

theorem den_closed (A : Ty) : ∀ (ρ : Env) (η : TEnv), ClosedEnv η → Closed (den A ρ η) := by
  induction A with
  | any => intro _ _ _ _ _ _ _; trivial
  | empty => intro _ _ _ _ _ h _; exact h
  | atom a => intro _ _ _ v w h e; simp only [den] at h ⊢; subst h; exact Ext.atom e
  | atoms => intro _ _ _ v w ⟨a, h⟩ e; subst h; exact ⟨a, Ext.atom e⟩
  | int => intro _ _ _ v w ⟨a, h⟩ e; subst h; exact ⟨a, Ext.int e⟩
  | eq | lt | holds | ext => intro _ _ _ _ _ h _; exact h
  | univL a => intro _ _ _ v w ⟨k, ek, S, hS⟩ e; exact ⟨k, ek, S, Interp.ext hS e⟩
  | sing a => intro _ _ _ v w ⟨r, er, hr⟩ e; exact ⟨r, er, e.symm.trans hr⟩
  | tvar n => intro _ η hη; exact hη n
  | univ j => intro _ _ _ v w ⟨S, hS⟩ e; exact ⟨S, Interp.ext hS e⟩
  | el a => intro _ _ _ v w ⟨c, S, j, ec, hc, hv⟩ e; exact ⟨c, S, j, ec, hc, Interp.closed hc v w hv e⟩
  | prod A B iha ihb =>
    intro ρ η hη v w ⟨v₁, v₂, hv, h₁, h₂⟩ e
    subst hv
    obtain ⟨w₁, w₂, rfl, e₁, e₂⟩ := Ext.pair e
    exact ⟨w₁, w₂, rfl, iha ρ η hη _ _ h₁ e₁, ihb ρ η hη _ _ h₂ e₂⟩
  | or A B iha ihb =>
    intro ρ η hη v w h e
    rcases h with h | h
    · exact .inl (iha ρ η hη _ _ h e)
    · exact .inr (ihb ρ η hη _ _ h e)
  | and A B iha ihb => intro ρ η hη v w h e; exact ⟨iha ρ η hη _ _ h.1 e, ihb ρ η hη _ _ h.2 e⟩
  | not A ih => intro ρ η hη v w h e h'; exact h (ih ρ η hη _ _ h' e.symm)
  | arr A B _ ihb =>
    intro ρ η hη v w ⟨b, hv, hf⟩ e
    subst hv
    obtain ⟨b', rfl, eb⟩ := Ext.clo e
    refine ⟨b', rfl, fun u hu => ?_⟩
    obtain ⟨r, er, hr⟩ := hf u hu
    obtain ⟨r', er', hrr⟩ := eb u r er
    exact ⟨r', er', ihb _ η hη _ _ hr hrr⟩
  | all A B _ ihb => intro ρ η hη v w h e u hu; exact ihb _ η hη _ _ (h u hu) e
  | ex A B _ ihb => intro ρ η hη v w ⟨u, hu, h⟩ e; exact ⟨u, hu, ihb _ η hη _ _ h e⟩
  | mu A ih =>
    intro ρ η hη
    have hit : ∀ n, Closed (iter (fun X => den A ρ (X ⊳ η)) n) := by
      intro n
      induction n with
      | zero => intro _ _ h _; exact h
      | succ n ihn => exact ih ρ _ (ClosedEnv.cons ihn hη)
    intro v w h e
    show iter _ (w.size + 1) w
    rw [← Ext.size e]
    exact hit _ v w h e
  | lfp A _ => intro ρ η _ v w h e X hX hpre; exact hX v w (h X hX hpre) e
  | allT A ih => intro ρ η hη v w h e X hX; exact ih ρ _ (ClosedEnv.cons hX hη) _ _ (h X hX) e
  | exT A ih => intro ρ η hη v w ⟨X, hX, h⟩ e; exact ⟨X, hX, ih ρ _ (ClosedEnv.cons hX hη) _ _ h e⟩

/-! ## Substitution up to extensional equality -/

/-- A terminating term and a value bisimilar to its value. -/
theorem ExtSub.entry {a : Tm} {u u' : Val} (ha : Eval a u) (hu : Ext u u') :
    (∀ n, E n a u'.tm) ∧ (∀ n, E n u'.tm a) := by
  constructor
  · intro n k w _ ev
    cases ha.det ev.eval
    exact ⟨u', Eval.tm u', Ext.toV _ _ _ hu⟩
  · intro n k w _ ev
    obtain ⟨rfl, rfl⟩ := EvalN.tm_inv ev
    exact ⟨u, ha, Ext.toV _ _ _ hu.symm⟩

/-- Substituting terms that evaluate to values bisimilar to `ρ'` is closing with `ρ'`, up to
bisimilarity, in both directions. -/
theorem tm_subst_ext (t : Tm) {σ : Nat → Tm} {ρ ρ' : Env}
    (h : ∀ i, t.occ i → ∃ u, Eval ((σ i).close ρ) u ∧ Ext u (ρ' i)) :
    (∀ w, Eval ((t.subst σ).close ρ) w → ∃ w', Eval (t.close ρ') w' ∧ Ext w w') ∧
    (∀ w', Eval (t.close ρ') w' → ∃ w, Eval ((t.subst σ).close ρ) w ∧ Ext w w') := by
  let τ : Nat → Tm := fun i => if t.occ i then (σ i).close ρ else (ρ' i).tm
  have e : (t.subst σ).close ρ = t.subst τ := by
    rw [Tm.close_subst]
    apply Tm.subst_congr
    intro i hi
    simp [τ, hi]
  have hσ : ExtSub τ fun i => (ρ' i).tm := by
    intro i
    by_cases hi : t.occ i
    · obtain ⟨u, eu, hu⟩ := h i hi
      right
      have : τ i = (σ i).close ρ := by simp [τ, hi]
      rw [this]; exact ExtSub.entry eu hu
    · right
      have : τ i = (ρ' i).tm := by simp [τ, hi]
      rw [this]; exact ExtSub.val_entry (Ext.refl _)
  rw [e]
  constructor
  · intro w ew; exact ext_subst t hσ ew
  · intro w' ew'
    obtain ⟨w, ew, hw⟩ := ext_subst t hσ.symm ew'
    exact ⟨w, ew, hw.symm⟩

/-- The condition under which `σ`, closed by `ρ`, stands for `ρ'` up to bisimilarity. -/
def SubstExt (A : Ty) (σ : Nat → Tm) (ρ ρ' : Env) : Prop :=
  ∀ i, A.occ i → ∃ u, Eval ((σ i).close ρ) u ∧ Ext u (ρ' i)

theorem SubstExt.up {B : Ty} {σ : Nat → Tm} {ρ ρ' : Env} (u : Val)
    (h : ∀ i, B.occ (i + 1) → ∃ x, Eval ((σ i).close ρ) x ∧ Ext x (ρ' i)) :
    SubstExt B (ups σ) (u ⊳ ρ) (u ⊳ ρ') := by
  intro i hi
  cases i with
  | zero => exact ⟨u, by simp [ups, Tm.close, Tm.subst, Eval.tm], Ext.refl u⟩
  | succ i =>
    simp only [ups, scons_succ, Tm.close_shift]
    exact h i hi

theorem eq_ext_iff {a b a' b' : Tm}
    (ha : (∀ w, Eval a w → ∃ w', Eval a' w' ∧ Ext w w') ∧ (∀ w', Eval a' w' → ∃ w, Eval a w ∧ Ext w w'))
    (hb : (∀ w, Eval b w → ∃ w', Eval b' w' ∧ Ext w w') ∧ (∀ w', Eval b' w' → ∃ w, Eval b w ∧ Ext w w')) :
    (∃ v w, Eval a v ∧ Eval b w ∧ Ext v w) ↔ (∃ v w, Eval a' v ∧ Eval b' w ∧ Ext v w) := by
  constructor
  · rintro ⟨v, w, ev, ew, h⟩
    obtain ⟨v', ev', hv⟩ := ha.1 v ev
    obtain ⟨w', ew', hw⟩ := hb.1 w ew
    exact ⟨v', w', ev', ew', hv.symm.trans (h.trans hw)⟩
  · rintro ⟨v', w', ev', ew', h⟩
    obtain ⟨v, ev, hv⟩ := ha.2 v' ev'
    obtain ⟨w, ew, hw⟩ := hb.2 w' ew'
    exact ⟨v, w, ev, ew, hv.trans (h.trans hw.symm)⟩

theorem den_subst_ext (A : Ty) : ∀ (σ : Nat → Tm) (ρ ρ' : Env) (η : TEnv), SubstExt A σ ρ ρ' →
    ∀ v, (den (A.subst σ) ρ η v ↔ den A ρ' η v) := by
  induction A with
  | any | empty | atom | atoms | int | tvar | univ => intro σ ρ ρ' η _ v; exact Iff.rfl
  | prod A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => h i (by simp [Ty.occ, hi])
    have hb := ihb σ ρ ρ' η fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den, ha, hb]
  | or A B iha ihb | and A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => h i (by simp [Ty.occ, hi])
    have hb := ihb σ ρ ρ' η fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den, ha, hb]
  | not A ih => intro σ ρ ρ' η h v; simp only [Ty.subst, den, ih σ ρ ρ' η h]
  | mu A ih | lfp A ih | allT A ih | exT A ih =>
    intro σ ρ ρ' η h v
    have hp : ∀ X w, den (A.subst σ) ρ (X ⊳ η) w ↔ den A ρ' (X ⊳ η) w := fun X w => ih σ ρ ρ' _ h w
    have : (fun X => den (A.subst σ) ρ (X ⊳ η)) = (fun X => den A ρ' (X ⊳ η)) :=
      funext fun X => funext fun w => propext (hp X w)
    simp only [Ty.subst, den, this, hp]
  | arr A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => h i (by simp [Ty.occ, hi])
    have hb : ∀ u, SubstExt B (ups σ) (u ⊳ ρ) (u ⊳ ρ') := fun u => SubstExt.up u fun i hi =>
      h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den, ha]
    constructor
    · rintro ⟨b, rfl, hf⟩
      exact ⟨b, rfl, fun u hu => let ⟨w, ev, hw⟩ := hf u hu; ⟨w, ev, (ihb _ _ _ η (hb u) w).mp hw⟩⟩
    · rintro ⟨b, rfl, hf⟩
      exact ⟨b, rfl, fun u hu => let ⟨w, ev, hw⟩ := hf u hu; ⟨w, ev, (ihb _ _ _ η (hb u) w).mpr hw⟩⟩
  | all A B iha ihb | ex A B iha ihb =>
    intro σ ρ ρ' η h v
    have ha := iha σ ρ ρ' η fun i hi => h i (by simp [Ty.occ, hi])
    have hb : ∀ u, SubstExt B (ups σ) (u ⊳ ρ) (u ⊳ ρ') := fun u => SubstExt.up u fun i hi =>
      h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den, ha, fun u => ihb _ _ _ η (hb u) v]
  | eq a b | ext a b =>
    intro σ ρ ρ' η h v
    have ha := tm_subst_ext a (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    have hb := tm_subst_ext b (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den]
    exact eq_ext_iff ha hb
  | lt a b =>
    intro σ ρ ρ' η h v
    have ha := tm_subst_ext a (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    have hb := tm_subst_ext b (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den]
    constructor
    · rintro ⟨u, w, eu, ew, hl⟩
      obtain ⟨u', eu', hu⟩ := ha.1 u eu
      obtain ⟨w', ew', hw⟩ := hb.1 w ew
      exact ⟨u', w', eu', ew', by rw [← Ext.size hu, ← Ext.size hw]; exact hl⟩
    · rintro ⟨u', w', eu', ew', hl⟩
      obtain ⟨u, eu, hu⟩ := ha.2 u' eu'
      obtain ⟨w, ew, hw⟩ := hb.2 w' ew'
      exact ⟨u, w, eu, ew, by rw [Ext.size hu, Ext.size hw]; exact hl⟩
  | sing a =>
    intro σ ρ ρ' η h v
    have ha := tm_subst_ext a (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den]
    constructor
    · rintro ⟨w, ew, hw⟩
      obtain ⟨w', ew', hw'⟩ := ha.1 w ew
      exact ⟨w', ew', hw.trans hw'⟩
    · rintro ⟨w', ew', hw⟩
      obtain ⟨w, ew, hw'⟩ := ha.2 w' ew'
      exact ⟨w, ew, hw.trans hw'.symm⟩
  | el a | holds a =>
    intro σ ρ ρ' η h v
    have ha := tm_subst_ext a (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den]
    constructor
    · rintro ⟨c, S, j, ec, hc, hv⟩
      obtain ⟨c', ec', e⟩ := ha.1 c ec
      exact ⟨c', S, j, ec', Interp.ext hc e, hv⟩
    · rintro ⟨c', S, j, ec', hc, hv⟩
      obtain ⟨c, ec, e⟩ := ha.2 c' ec'
      exact ⟨c, S, j, ec, Interp.ext hc e.symm, hv⟩
  | univL a =>
    intro σ ρ ρ' η h v
    have ha := tm_subst_ext a (σ := σ) (ρ := ρ) (ρ' := ρ') fun i hi => h i (by simp [Ty.occ, hi])
    simp only [Ty.subst, den]
    constructor
    · rintro ⟨k, ek, hk⟩
      obtain ⟨c', ec', e⟩ := ha.1 _ ek
      rw [Ext.int e] at ec'
      exact ⟨k, ec', hk⟩
    · rintro ⟨k, ek, hk⟩
      obtain ⟨c, ec, e⟩ := ha.2 _ ek
      rw [Ext.int e.symm] at ec
      exact ⟨k, ec, hk⟩

/-- **Instantiating a binder with a term is binding its value**, anywhere in the type. -/
theorem den_inst_ext {B : Ty} {a : Tm} {ρ : Env} {u : Val} (ha : Eval (a.close ρ) u) (η : TEnv) (v : Val) :
    den (B.inst a) ρ η v ↔ den B (u ⊳ ρ) η v := by
  apply den_subst_ext
  intro i _
  cases i with
  | zero => exact ⟨u, by simpa using ha, Ext.refl u⟩
  | succ i => exact ⟨ρ i, by simp [Tm.close, Tm.subst, Eval.tm], Ext.refl _⟩

/-- Types depend on their variables only up to bisimilarity. -/
theorem den_env (A : Ty) {ρ ρ' : Env} (h : ∀ i, Ext (ρ i) (ρ' i)) (η : TEnv) (v : Val) :
    den A ρ η v ↔ den A ρ' η v := by
  have := den_subst_ext A Tm.var ρ ρ' η (fun i _ => ⟨ρ i, by simp [Tm.close, Tm.subst, Eval.tm], h i⟩) v
  rwa [Ty.subst_var] at this

end SetTT
