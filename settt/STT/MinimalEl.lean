import STT.Minimal

/-!
# `el` is necessary

Without `el`, types see a set only through equality and rank. Swapping the sets `{a}` and
`{b}` wherever they occur outside other sets (`Sw`) preserves evaluation, equality, rank, and
therefore the denotation of every `el`-free type (`den_sw`). It does not preserve membership:
`a ∈ {a}` but `a ∉ {b}`. So no `el`-free type expresses `x ∈ y` (`el_necessary`).
-/

namespace STT
namespace Swap

def s₁ : D := .set Unit fun _ => .atom "a"
def s₂ : D := .set Unit fun _ => .atom "b"

theorem s_ne : ¬Ext s₁ s₂ := by
  intro h
  have := Ext.step h
  simp only [Step, s₁, s₂] at this
  obtain ⟨b, hb⟩ := this.1 ()
  simp [Ext.atom_iff] at hb

theorem setOf₁ {s : D} (h : Ext s s₁) : IsSet s := IsSet.ext (s := s₁) trivial h.symm
theorem setOf₂ {s : D} (h : Ext s s₂) : IsSet s := IsSet.ext (s := s₂) trivial h.symm

/-- Related values: `{a}` and `{b}` exchanged, other sets kept, recursively through pairs and
closure environments (but not inside sets). -/
inductive Sw : D → D → Prop
  | atom (a : String) : Sw (.atom a) (.atom a)
  | int (n : Int) : Sw (.int n) (.int n)
  | pair {a b a' b' : D} : Sw a a' → Sw b b' → Sw (.pair a b) (.pair a' b')
  | clo {σ σ' : Nat → PV} (b : Tm) : (∀ i, Sw (σ i).emb (σ' i).emb) → Sw (.clo σ b) (.clo σ' b)
  | swap {s s' : D} : Ext s s₁ → Ext s' s₂ → Sw s s'
  | swap' {s s' : D} : Ext s s₂ → Ext s' s₁ → Sw s s'
  | keep {s s' : D} : IsSet s → Ext s s' → ¬Ext s s₁ → ¬Ext s s₂ → Sw s s'

theorem Sw.symm {v v' : D} (h : Sw v v') : Sw v' v := by
  induction h with
  | atom a => exact .atom a
  | int n => exact .int n
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | clo b _ ih => exact .clo b ih
  | swap h₁ h₂ => exact .swap' h₂ h₁
  | swap' h₁ h₂ => exact .swap h₂ h₁
  | keep hs e n₁ n₂ => exact .keep (hs.ext e) e.symm (fun h => n₁ (e.trans h)) (fun h => n₂ (e.trans h))

theorem Sw.reflPV : ∀ p : PV, Sw p.emb p.emb
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair (reflPV a) (reflPV b)
  | .clo σ b => .clo b fun i => reflPV (σ i)

open Classical in
/-- A partner of every value. Closures hold no sets, so they are their own partners. -/
noncomputable def sw : D → D
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair (sw a) (sw b)
  | .clo σ b => .clo σ b
  | .set α f => if Ext (.set α f) s₁ then s₂ else if Ext (.set α f) s₂ then s₁ else .set α f

theorem Sw.partner : ∀ v : D, Sw v (sw v)
  | .atom a => .atom a
  | .int n => .int n
  | .pair a b => .pair (partner a) (partner b)
  | .clo σ b => .clo b fun i => Sw.reflPV (σ i)
  | .set α f => by
    by_cases h₁ : Ext (.set α f) s₁
    · simp only [sw, h₁, ite_true]; exact .swap h₁ (Ext.refl _)
    · by_cases h₂ : Ext (.set α f) s₂
      · simp only [sw, h₁, h₂, ite_true, ite_false]; exact .swap' h₂ (Ext.refl _)
      · simp only [sw, h₁, h₂, ite_false]; exact .keep trivial (Ext.refl _) h₁ h₂

/-! ## Inversions -/

theorem Sw.atom_inv {a : String} {v' : D} (h : Sw (.atom a) v') : v' = .atom a := by
  cases h with
  | atom => rfl
  | swap h₁ _ => exact False.elim (setOf₁ h₁)
  | swap' h₁ _ => exact False.elim (setOf₂ h₁)
  | keep hs _ _ _ => exact False.elim hs

theorem Sw.int_inv {n : Int} {v' : D} (h : Sw (.int n) v') : v' = .int n := by
  cases h with
  | int => rfl
  | swap h₁ _ => exact False.elim (setOf₁ h₁)
  | swap' h₁ _ => exact False.elim (setOf₂ h₁)
  | keep hs _ _ _ => exact False.elim hs

theorem Sw.pair_inv {a b v' : D} (h : Sw (.pair a b) v') :
    ∃ a' b', v' = .pair a' b' ∧ Sw a a' ∧ Sw b b' := by
  cases h with
  | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | swap h₁ _ => exact False.elim (setOf₁ h₁)
  | swap' h₁ _ => exact False.elim (setOf₂ h₁)
  | keep hs _ _ _ => exact False.elim hs

theorem Sw.clo_inv {σ : Nat → PV} {b : Tm} {v' : D} (h : Sw (.clo σ b) v') :
    ∃ σ', v' = .clo σ' b ∧ ∀ i, Sw (σ i).emb (σ' i).emb := by
  cases h with
  | clo _ h => exact ⟨_, rfl, h⟩
  | swap h₁ _ => exact False.elim (setOf₁ h₁)
  | swap' h₁ _ => exact False.elim (setOf₂ h₁)
  | keep hs _ _ _ => exact False.elim hs

theorem Sw.isSet {v v' : D} (h : Sw v v') (hs : IsSet v) : IsSet v' := by
  cases h with
  | swap _ h₂ => exact setOf₂ h₂
  | swap' _ h₂ => exact setOf₁ h₂
  | keep _ e _ _ => exact hs.ext e
  | _ => exact False.elim hs

theorem isData_set {s : D} (hs : IsSet s) : s.isData = false := by
  cases s <;> simp_all [IsSet, D.isData]

theorem Sw.data {v v' : D} (h : Sw v v') (hd : v.isData = true) : v' = v := by
  induction h with
  | atom => rfl
  | int => rfl
  | pair _ _ ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hd; rw [ih₁ hd.1, ih₂ hd.2]
  | clo => simp [D.isData] at hd
  | swap h₁ _ => simp [isData_set (setOf₁ h₁)] at hd
  | swap' h₁ _ => simp [isData_set (setOf₂ h₁)] at hd
  | keep hs _ _ _ => simp [isData_set hs] at hd

theorem Sw.refl_data : ∀ {v : D}, v.isData = true → Sw v v
  | .atom a, _ => .atom a
  | .int n, _ => .int n
  | .pair a b, hd => by
    simp only [D.isData, Bool.and_eq_true] at hd; exact .pair (refl_data hd.1) (refl_data hd.2)
  | .clo _ _, hd | .set _ _, hd => by simp [D.isData] at hd

/-! ## Programs cannot tell the swapped sets apart -/

theorem check_set (t : Test) {α β : Type} {f : α → D} {g : β → D} :
    t.check (.set α f) = t.check (.set β g) := by
  induction t <;> simp_all [Test.check]

theorem check_of_set (t : Test) {s s' : D} (hs : IsSet s) (hs' : IsSet s') : t.check s = t.check s' := by
  cases s <;> cases s' <;> simp_all [IsSet]
  exact check_set t

theorem Sw.check {v v' : D} (h : Sw v v') : ∀ t : Test, t.check v = t.check v' := by
  induction h with
  | atom a => intro t; rfl
  | int n => intro t; rfl
  | pair _ _ ih₁ ih₂ =>
    intro t
    induction t with
    | prod s t => simp [Test.check, ih₁, ih₂]
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl
  | clo b _ _ =>
    intro t
    induction t with
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl
  | swap h₁ h₂ => intro t; exact check_of_set t (setOf₁ h₁) (setOf₂ h₂)
  | swap' h₁ h₂ => intro t; exact check_of_set t (setOf₂ h₁) (setOf₁ h₂)
  | keep hs e _ _ => intro t; exact check_of_set t hs (hs.ext e)

theorem toPV_set {v : D} (h : IsSet v) : v.toPV = .atom "nil" := by
  cases v <;> simp_all [IsSet, D.toPV]

theorem Sw.toPV {v v' : D} (h : Sw v v') : Sw v.toPV.emb v'.toPV.emb := by
  induction h with
  | atom a => exact .atom a
  | int n => exact .int n
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | clo b h => exact .clo b h
  | swap h₁ h₂ => rw [toPV_set (setOf₁ h₁), toPV_set (setOf₂ h₂)]; exact .atom _
  | swap' h₁ h₂ => rw [toPV_set (setOf₂ h₁), toPV_set (setOf₁ h₂)]; exact .atom _
  | keep hs e _ _ => rw [toPV_set hs, toPV_set (hs.ext e)]; exact .atom _

theorem Eval.sw {σ : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) :
    ∀ σ', (∀ i, Sw (σ i) (σ' i)) → ∃ v', Eval σ' t v' ∧ Sw v v' := by
  induction h with
  | var σ i => intro σ' hσ; exact ⟨_, .var σ' i, hσ i⟩
  | atom σ a => intro σ' _; exact ⟨_, .atom σ' a, .atom a⟩
  | int σ n => intro σ' _; exact ⟨_, .int σ' n, .int n⟩
  | pair _ _ iha ihb =>
    intro σ' hσ
    obtain ⟨v', ha, hv⟩ := iha σ' hσ
    obtain ⟨w', hb, hw⟩ := ihb σ' hσ
    exact ⟨_, .pair ha hb, .pair hv hw⟩
  | fst _ ih =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ih σ' hσ
    obtain ⟨a', b', rfl, h₁, _⟩ := hs.pair_inv
    exact ⟨a', .fst hz, h₁⟩
  | snd _ ih =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ih σ' hσ
    obtain ⟨a', b', rfl, _, h₂⟩ := hs.pair_inv
    exact ⟨b', .snd hz, h₂⟩
  | fix σ b => intro σ' hσ; exact ⟨_, .fix σ' b, .clo b fun i => (hσ i).toPV⟩
  | app _ _ _ ihf iha ihb =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ihf σ' hσ
    obtain ⟨τ', rfl, hτ⟩ := hs.clo_inv
    obtain ⟨u', hu, hsu⟩ := iha σ' hσ
    obtain ⟨w', hw, hsw⟩ := ihb (u' ⊳ .clo τ' _ ⊳ embE τ') (by
      intro i; rcases i with _ | _ | i
      · exact hsu
      · exact .clo _ hτ
      · exact hτ i)
    exact ⟨w', .app hz hu hw, hsw⟩
  | caseT _ hc _ ihe ih₁ =>
    intro σ' hσ
    obtain ⟨v', he, hv⟩ := ihe σ' hσ
    obtain ⟨w', h₁, hw⟩ := ih₁ σ' hσ
    exact ⟨w', .caseT he (by rw [← hv.check]; exact hc) h₁, hw⟩
  | caseF _ hc _ ihe ih₂ =>
    intro σ' hσ
    obtain ⟨v', he, hv⟩ := ihe σ' hσ
    obtain ⟨w', h₂, hw⟩ := ih₂ σ' hσ
    exact ⟨w', .caseF he (by rw [← hv.check]; exact hc) h₂, hw⟩
  | prim _ _ hp iha ihb =>
    intro σ' hσ
    obtain ⟨A', ha, hA⟩ := iha σ' hσ
    obtain ⟨B', hb, hB⟩ := ihb σ' hσ
    obtain ⟨dA, dB, dw⟩ := primOp_data hp
    obtain rfl := hA.data dA
    obtain rfl := hB.data dB
    exact ⟨_, .prim ha hb hp, Sw.refl_data dw⟩

theorem Apply.sw {f f' u u' w : D} (h : Apply f u w) (hf : Sw f f') (hu : Sw u u') :
    ∃ w', Apply f' u' w' ∧ Sw w w' := by
  cases f with
  | clo τ b =>
    obtain ⟨τ', rfl, hτ⟩ := hf.clo_inv
    exact Eval.sw (σ := u ⊳ .clo τ b ⊳ embE τ) h _ (by
      intro i; rcases i with _ | _ | i
      · exact hu
      · exact .clo b hτ
      · exact hτ i)
  | _ => exact h.elim

/-! ## Equality and rank are preserved -/

theorem Sw.ext_set {a a' b b' : D} (ha : Sw a a') (hb : Sw b b') (hs : IsSet a) (e : Ext a b) :
    Ext a' b' := by
  have hsb : IsSet b := hs.ext e
  cases ha with
  | swap h₁ h₂ =>
    cases hb with
    | swap _ k₂ => exact h₂.trans k₂.symm
    | swap' k₁ _ => exact (s_ne (h₁.symm.trans (e.trans k₁))).elim
    | keep _ _ n₁ _ => exact (n₁ (e.symm.trans h₁)).elim
    | _ => exact False.elim hsb
  | swap' h₁ h₂ =>
    cases hb with
    | swap k₁ _ => exact (s_ne (k₁.symm.trans (e.symm.trans h₁))).elim
    | swap' _ k₂ => exact h₂.trans k₂.symm
    | keep _ _ _ n₂ => exact (n₂ (e.symm.trans h₁)).elim
    | _ => exact False.elim hsb
  | keep _ e' n₁ n₂ =>
    cases hb with
    | swap k₁ _ => exact (n₁ (e.trans k₁)).elim
    | swap' k₁ _ => exact (n₂ (e.trans k₁)).elim
    | keep _ e'' _ _ => exact e'.symm.trans (e.trans e'')
    | _ => exact False.elim hsb
  | _ => exact False.elim hs

def SwB (a' b' : D) : Prop := (∃ a b, Sw a a' ∧ Sw b b' ∧ Ext a b) ∨ Ext a' b'

theorem Sw.ext {u u' v v' : D} (hu : Sw u u') (hv : Sw v v') (e : Ext u v) : Ext u' v' := by
  refine Ext.coind (R := SwB) ?_ (.inl ⟨u, v, hu, hv, e⟩)
  intro a' b' hB
  rcases hB with ⟨a, b, ha, hb, e⟩ | e
  · by_cases hs : IsSet a
    · exact Step.mono (fun _ _ h => .inr h) _ _ (Ext.step (ha.ext_set hb hs e))
    · cases ha with
      | atom x =>
        have := Ext.atom_iff.1 e; subst this
        rw [hb.atom_inv]; rfl
      | int n =>
        have := Ext.int_iff.1 e; subst this
        rw [hb.int_inv]; rfl
      | pair h₁ h₂ =>
        obtain ⟨c, d, rfl, e₁, e₂⟩ := Ext.pair_inv e
        obtain ⟨c', d', rfl, k₁, k₂⟩ := hb.pair_inv
        exact ⟨.inl ⟨_, _, h₁, k₁, e₁⟩, .inl ⟨_, _, h₂, k₂, e₂⟩⟩
      | clo x hσ =>
        obtain ⟨τ, y, rfl⟩ := Ext.clo_inv e
        obtain ⟨τ', rfl, hτ⟩ := hb.clo_inv
        constructor
        · intro u' w' hw'
          have hu := Sw.partner u'
          obtain ⟨w, hw, hsw⟩ := Apply.sw hw' (Sw.clo x hσ).symm hu
          obtain ⟨z, hz, ez⟩ := Ext.apply e hw
          obtain ⟨z', hz', hsz⟩ := Apply.sw hz (Sw.clo y hτ) hu.symm
          exact ⟨z', hz', .inl ⟨w, z, hsw.symm, hsz, ez⟩⟩
        · intro u' z' hz'
          have hu := Sw.partner u'
          obtain ⟨z, hz, hsz⟩ := Apply.sw hz' (Sw.clo y hτ).symm hu
          obtain ⟨w, hw, ew⟩ := Ext.apply e.symm hz
          obtain ⟨w', hw', hsw⟩ := Apply.sw hw (Sw.clo x hσ) hu.symm
          exact ⟨w', hw', .inl ⟨w, z, hsw, hsz.symm, ew.symm⟩⟩
      | swap h₁ _ => exact absurd (setOf₁ h₁) hs
      | swap' h₁ _ => exact absurd (setOf₂ h₁) hs
      | keep h _ _ _ => exact absurd h hs
  · exact Step.mono (fun _ _ h => .inr h) _ _ (Ext.step e)

theorem rk₁₂ : ∀ n, Rk s₁ n → Rk s₂ n
  | 0, h => h
  | _ + 1, _ => fun _ => trivial

theorem rk₂₁ : ∀ n, Rk s₂ n → Rk s₁ n
  | 0, h => h
  | _ + 1, _ => fun _ => trivial

theorem Sw.rk {v v' : D} (h : Sw v v') : ∀ n, Rk v n → Rk v' n := by
  induction h with
  | atom => intro n _; trivial
  | int => intro n _; trivial
  | pair _ _ ih₁ ih₂ => intro n h; exact ⟨ih₁ n h.1, ih₂ n h.2⟩
  | clo => intro n _; trivial
  | swap h₁ h₂ => intro n h; exact Rk.ext h₂.symm (rk₁₂ n (Rk.ext h₁ h))
  | swap' h₁ h₂ => intro n h; exact Rk.ext h₂.symm (rk₂₁ n (Rk.ext h₁ h))
  | keep _ e _ _ => intro n h; exact Rk.ext e h

/-! ## Types without `el` cannot tell the swapped sets apart -/

def TRel (η η' : TEnv) : Prop := ∀ X v v', Sw v v' → (η X v ↔ η' X v')

theorem TRel.symm {η η' : TEnv} (h : TRel η η') : TRel η' η :=
  fun X v v' hv => (h X v' v hv.symm).symm

end Swap

open Swap

def Ty.noEl : Ty → Bool
  | .prod A B | .arr A B | .or A B | .big A B => A.noEl && B.noEl
  | .not A | .mu A => A.noEl
  | .el _ => false
  | _ => true

theorem den_sw (T : Ty) (hT : T.noEl = true) : ∀ (ρ ρ' : Env) (η η' : TEnv),
    (∀ i, Sw (ρ i) (ρ' i)) → TRel η η' → ∀ v v', Sw v v' → den T ρ η v → den T ρ' η' v' := by
  induction T with
  | atom a => intro _ _ _ _ _ _ v v' hv h; subst h; exact hv.atom_inv
  | atoms => intro _ _ _ _ _ _ v v' hv ⟨a, h⟩; subst h; exact ⟨a, hv.atom_inv⟩
  | num n => intro _ _ _ _ _ _ v v' hv h; subst h; exact hv.int_inv
  | ints => intro _ _ _ _ _ _ v v' hv ⟨n, h⟩; subst h; exact ⟨n, hv.int_inv⟩
  | prod A B iha ihb =>
    simp only [Ty.noEl, Bool.and_eq_true] at hT
    intro ρ ρ' η η' hρ hη v v' hv ⟨a, b, h, ha, hb⟩
    subst h
    obtain ⟨a', b', rfl, k₁, k₂⟩ := hv.pair_inv
    exact ⟨a', b', rfl, iha hT.1 ρ ρ' η η' hρ hη _ _ k₁ ha, ihb hT.2 ρ ρ' η η' hρ hη _ _ k₂ hb⟩
  | arr A B iha ihb =>
    simp only [Ty.noEl, Bool.and_eq_true] at hT
    intro ρ ρ' η η' hρ hη v v' hv ⟨⟨σ, b, h⟩, hf⟩
    subst h
    obtain ⟨σ', rfl, hσ⟩ := hv.clo_inv
    refine ⟨⟨σ', b, rfl⟩, fun u' hu' w' hw' => ?_⟩
    have hp := Sw.partner u'
    have hu := iha hT.1 ρ' ρ η' η (fun i => (hρ i).symm) hη.symm _ _ hp hu'
    obtain ⟨w, hw, hsw⟩ := Apply.sw hw' hv.symm hp
    exact ihb hT.2 ρ ρ' η η' hρ hη _ _ hsw.symm (hf _ hu w hw)
  | or A B iha ihb =>
    simp only [Ty.noEl, Bool.and_eq_true] at hT
    intro ρ ρ' η η' hρ hη v v' hv h
    rcases h with h | h
    · exact .inl (iha hT.1 ρ ρ' η η' hρ hη _ _ hv h)
    · exact .inr (ihb hT.2 ρ ρ' η η' hρ hη _ _ hv h)
  | not A ih =>
    simp only [Ty.noEl] at hT
    intro ρ ρ' η η' hρ hη v v' hv h h'
    exact h (ih hT ρ' ρ η' η (fun i => (hρ i).symm) hη.symm _ _ hv.symm h')
  | empty => intro _ _ _ _ _ _ _ _ _ h; exact h
  | tvar X => intro _ _ η η' _ hη v v' hv h; exact (hη X v v' hv).1 h
  | mu A ih =>
    simp only [Ty.noEl] at hT
    intro ρ ρ' η η' hρ hη v v' hv h X' hX' hpre
    let X : D → Prop := fun w => ∀ w', Sw w w' → X' w'
    have hXc : Closed X := fun w w₂ hw e w' hs =>
      hX' _ _ (hw _ (Sw.partner w)) (Sw.ext (Sw.partner w) hs e)
    have hrel : TRel (X ⊳ η) (X' ⊳ η') := by
      intro Y w w' hs
      rcases Y with _ | Y
      · exact ⟨fun hw => hw w' hs, fun hw w'' hs' => hX' _ _ hw (Sw.ext hs hs' (Ext.refl w))⟩
      · exact hη Y w w' hs
    refine h X hXc (fun w hw w' hs => hpre w' (ih hT ρ ρ' _ _ hρ hrel w w' hs hw)) v' hv
  | sing x => intro ρ ρ' _ _ hρ _ v v' hv h; exact Sw.ext hv (hρ x) h
  | big A B iha ihb =>
    simp only [Ty.noEl, Bool.and_eq_true] at hT
    intro ρ ρ' η η' hρ hη v v' hv ⟨u, hu, hb⟩
    refine ⟨sw u, iha hT.1 ρ ρ' η η' hρ hη _ _ (Sw.partner u) hu,
      ihb hT.2 (u ⊳ ρ) (sw u ⊳ ρ') η η' ?_ hη _ _ hv hb⟩
    intro i; rcases i with _ | i
    · exact Sw.partner u
    · exact hρ i
  | univ n => intro _ _ _ _ _ _ v v' hv ⟨hs, hr⟩; exact ⟨hv.isSet hs, hv.rk _ hr⟩
  | el => simp [Ty.noEl] at hT
  | val t =>
    intro _ _ _ _ _ _ v v' hv ⟨w, hw, e⟩
    obtain ⟨w₂, hw₂, hs⟩ := Eval.sw hw (fun _ => default) (fun _ => Sw.atom "nil")
    rw [← hw.det hw₂] at hs
    exact ⟨w, hw, Sw.ext hv hs e⟩

/-- **`el` is necessary.** No type without `el` expresses `x ∈ y`. -/
theorem el_necessary :
    ¬∃ T : Ty, T.noEl = true ∧ ∀ (ρ : Env) (v : D), den T ρ η₀ v ↔ Mem (ρ 0) (ρ 1) := by
  rintro ⟨T, hT, hdef⟩
  let ρ₁ : Env := .atom "a" ⊳ s₁ ⊳ fun _ => default
  let ρ₂ : Env := .atom "a" ⊳ s₂ ⊳ fun _ => default
  have hρ : ∀ i, Sw (ρ₁ i) (ρ₂ i) := by
    intro i; rcases i with _ | _ | i
    · exact .atom "a"
    · exact .swap (Ext.refl _) (Ext.refl _)
    · exact .atom "nil"
  have h₁ : den T ρ₁ η₀ default := (hdef ρ₁ default).2 (by
    simp only [ρ₁, cons_zero, cons_succ, s₁, Mem]; exact ⟨(), Ext.refl _⟩)
  have h₂ := den_sw T hT ρ₁ ρ₂ η₀ η₀ hρ (fun _ _ _ _ => Iff.rfl) _ _ (.atom "nil") h₁
  have := (hdef ρ₂ default).1 h₂
  simp only [ρ₂, cons_zero, cons_succ, s₂, Mem] at this
  obtain ⟨_, e⟩ := this
  simp [Ext.atom_iff] at e

end STT
