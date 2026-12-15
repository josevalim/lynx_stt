import STT.Ext

/-!
# Closed programs

A program evaluates the same way, up to extensional equality, in environments that agree on
its free variables. The relation `Rel` relates values that differ only in the parts of
closure environments their bodies cannot see. It is defined syntactically, so evaluation
preserves it by a plain induction, and it is a bisimulation, so it is included in `Ext`.

In particular a closed program has the same value, up to `Ext`, in every environment.
-/

namespace STT

/-- `t.closedAt n`: the free variables of `t` are below `n`. -/
def Tm.closedAt : Nat → Tm → Bool
  | n, .var i => decide (i < n)
  | _, .atom _ | _, .int _ => true
  | n, .pair a b | n, .app a b | n, .prim _ a b => a.closedAt n && b.closedAt n
  | n, .fst a | n, .snd a => a.closedAt n
  | n, .fix b => b.closedAt (n + 2)
  | n, .case e _ e₁ e₂ => e.closedAt n && e₁.closedAt n && e₂.closedAt n

/-- A bound on the free variables. -/
def Tm.bound : Tm → Nat
  | .var i => i + 1
  | .atom _ | .int _ => 0
  | .pair a b | .app a b | .prim _ a b => max a.bound b.bound
  | .fst a | .snd a => a.bound
  | .fix b => b.bound - 2
  | .case e _ e₁ e₂ => max e.bound (max e₁.bound e₂.bound)

theorem Tm.closedAt_mono (t : Tm) : ∀ {n m : Nat}, n ≤ m → t.closedAt n = true → t.closedAt m = true := by
  induction t with
  | var i => intro n m h; simp [Tm.closedAt]; omega
  | atom | int => intros; rfl
  | pair a b iha ihb | app a b iha ihb | prim _ a b iha ihb =>
    intro n m h; simp only [Tm.closedAt, Bool.and_eq_true]; exact fun ⟨h₁, h₂⟩ => ⟨iha h h₁, ihb h h₂⟩
  | fst a ih | snd a ih => intro n m h; exact ih h
  | fix b ih => intro n m h; exact ih (by omega)
  | case e _ e₁ e₂ ihe ih₁ ih₂ =>
    intro n m h; simp only [Tm.closedAt, Bool.and_eq_true]
    exact fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨ihe h h₁, ih₁ h h₂⟩, ih₂ h h₃⟩

theorem Tm.closedAt_bound (t : Tm) : t.closedAt t.bound = true := by
  induction t with
  | var i => simp [Tm.closedAt, Tm.bound]
  | atom | int => rfl
  | pair a b iha ihb | app a b iha ihb | prim _ a b iha ihb =>
    simp only [Tm.closedAt, Tm.bound, Bool.and_eq_true]
    exact ⟨a.closedAt_mono (by omega) iha, b.closedAt_mono (by omega) ihb⟩
  | fst a ih | snd a ih => exact ih
  | fix b ih => exact b.closedAt_mono (by simp [Tm.bound]; omega) ih
  | case e _ e₁ e₂ ihe ih₁ ih₂ =>
    simp only [Tm.closedAt, Tm.bound, Bool.and_eq_true]
    exact ⟨⟨e.closedAt_mono (by omega) ihe, e₁.closedAt_mono (by omega) ih₁⟩,
      e₂.closedAt_mono (by omega) ih₂⟩

/-- Values equal but for the parts of closure environments that their bodies cannot see. -/
inductive Rel : D → D → Prop where
  | refl (v : D) : Rel v v
  | pair {a b c d : D} : Rel a c → Rel b d → Rel (.pair a b) (.pair c d)
  | clo {σ σ' : Nat → PV} {b : Tm} (n : Nat) : b.closedAt (n + 2) = true →
      (∀ i, i < n → Rel (σ i).emb (σ' i).emb) → Rel (.clo σ b) (.clo σ' b)

namespace Rel

theorem symm {v w : D} (h : Rel v w) : Rel w v := by
  induction h with
  | refl => exact .refl _
  | pair _ _ iha ihb => exact .pair iha ihb
  | clo n hb _ ih => exact .clo n hb fun i hi => ih i hi

theorem pair_inv {a b w : D} (h : Rel (.pair a b) w) : ∃ c d, w = .pair c d ∧ Rel a c ∧ Rel b d := by
  cases h with
  | refl => exact ⟨a, b, rfl, .refl _, .refl _⟩
  | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem clo_inv {τ : Nat → PV} {b : Tm} {w : D} (h : Rel (.clo τ b) w) :
    ∃ τ' m, w = .clo τ' b ∧ b.closedAt (m + 2) = true ∧ ∀ i, i < m → Rel (τ i).emb (τ' i).emb := by
  cases h with
  | refl => exact ⟨τ, b.bound, rfl, b.closedAt_mono (by omega) b.closedAt_bound, fun i _ => .refl _⟩
  | clo m hb hτ => exact ⟨_, m, rfl, hb, hτ⟩

/-- Related values pass the same tests. -/
theorem check {v w : D} (h : Rel v w) (t : Test) : t.check v = t.check w := by
  induction h generalizing t with
  | refl => rfl
  | pair _ _ iha ihb =>
    induction t with
    | prod s t => simp only [Test.check, iha, ihb]
    | or s t ihs iht => simp only [Test.check, ihs, iht]
    | not t ih => simp only [Test.check, ih]
    | _ => rfl
  | clo =>
    induction t with
    | or s t ihs iht => simp only [Test.check, ihs, iht]
    | not t ih => simp only [Test.check, ih]
    | _ => rfl

/-- Related values are equal where they are data, and data exactly when the other is. -/
theorem data {v w : D} (h : Rel v w) : (v.isData = true → w = v) ∧ w.isData = v.isData := by
  induction h with
  | refl => exact ⟨fun _ => rfl, rfl⟩
  | pair _ _ iha ihb =>
    refine ⟨fun hd => ?_, ?_⟩
    · simp only [D.isData, Bool.and_eq_true] at hd
      rw [iha.1 hd.1, ihb.1 hd.2]
    · simp only [D.isData, iha.2, ihb.2]
  | clo => exact ⟨fun h => by simp [D.isData] at h, rfl⟩

theorem primOp {A A' B B' : D} (ha : Rel A A') (hb : Rel B B') (p : Prim) :
    STT.primOp p A' B' = STT.primOp p A B := by
  have key : ∀ {v w : D}, Rel v w → v.isData = false → ∀ p (x : D),
      STT.primOp p w x = none ∧ STT.primOp p x w = none ∧ STT.primOp p v x = none ∧ STT.primOp p x v = none := by
    intro v w h hv p x
    have hw : w.isData = false := by rw [h.data.2, hv]
    have nd : ∀ u : D, u.isData = false → ∀ p (x : D), STT.primOp p u x = none ∧ STT.primOp p x u = none := by
      intro u hu p x
      cases p
      case eqv => simp [STT.primOp, hu]
      all_goals cases u <;> simp [D.isData] at hu <;> cases x <;> simp [STT.primOp]
    exact ⟨(nd w hw p x).1, (nd w hw p x).2, (nd v hv p x).1, (nd v hv p x).2⟩
  cases hA : A.isData
  · rw [(key ha hA p B').1, (key ha hA p B).2.2.1]
  · cases hB : B.isData
    · rw [(key hb hB p A').2.1, (key hb hB p A).2.2.2]
    · rw [ha.data.1 hA, hb.data.1 hB]

end Rel

/-- Taking the program part preserves `Rel`. -/
theorem Rel.toPV {v w : D} (h : Rel v w) : Rel v.toPV.emb w.toPV.emb := by
  induction h with
  | refl => exact .refl _
  | pair _ _ iha ihb => exact .pair iha ihb
  | clo n hb hσ => exact .clo n hb hσ

/-- Evaluation in related environments gives related results. -/
theorem Eval.rel {σ : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) :
    ∀ (σ' : Nat → D) (n : Nat), t.closedAt n = true → (∀ i, i < n → Rel (σ i) (σ' i)) →
      ∃ v', Eval σ' t v' ∧ Rel v v' := by
  induction h with
  | var σ i =>
    intro σ' n hc hσ
    simp only [Tm.closedAt, decide_eq_true_eq] at hc
    exact ⟨_, .var σ' i, hσ i hc⟩
  | atom σ a => intro σ' _ _ _; exact ⟨_, .atom σ' a, .refl _⟩
  | int σ k => intro σ' _ _ _; exact ⟨_, .int σ' k, .refl _⟩
  | pair _ _ iha ihb =>
    intro σ' n hc hσ
    simp only [Tm.closedAt, Bool.and_eq_true] at hc
    obtain ⟨v', ha, ra⟩ := iha σ' n hc.1 hσ
    obtain ⟨w', hb, rb⟩ := ihb σ' n hc.2 hσ
    exact ⟨_, .pair ha hb, .pair ra rb⟩
  | fst _ ih =>
    intro σ' n hc hσ
    obtain ⟨p, hp, rp⟩ := ih σ' n hc hσ
    obtain ⟨c, d, rfl, rc, _⟩ := rp.pair_inv
    exact ⟨c, .fst hp, rc⟩
  | snd _ ih =>
    intro σ' n hc hσ
    obtain ⟨p, hp, rp⟩ := ih σ' n hc hσ
    obtain ⟨c, d, rfl, _, rd⟩ := rp.pair_inv
    exact ⟨d, .snd hp, rd⟩
  | fix σ b =>
    intro σ' n hc hσ
    exact ⟨_, .fix σ' b, .clo n hc fun i hi => (hσ i hi).toPV⟩
  | @app σ f a τ b u w _ _ _ ihf iha ihb =>
    intro σ' n hc hσ
    simp only [Tm.closedAt, Bool.and_eq_true] at hc
    obtain ⟨F, hF, rF⟩ := ihf σ' n hc.1 hσ
    obtain ⟨τ', m, rfl, hb, hτ⟩ := rF.clo_inv
    obtain ⟨u', hu, ru⟩ := iha σ' n hc.2 hσ
    obtain ⟨w', hw, rw⟩ := ihb (u' ⊳ .clo τ' b ⊳ embE τ') (m + 2) hb fun i hi => by
      match i with
      | 0 => exact ru
      | 1 => exact .clo m hb hτ
      | i + 2 => exact hτ i (by omega)
    exact ⟨w', .app hF hu hw, rw⟩
  | caseT _ hc _ ihe ih₁ =>
    intro σ' n hcl hσ
    simp only [Tm.closedAt, Bool.and_eq_true] at hcl
    obtain ⟨v', he, rv⟩ := ihe σ' n hcl.1.1 hσ
    obtain ⟨w', h₁, rw⟩ := ih₁ σ' n hcl.1.2 hσ
    exact ⟨w', .caseT he (by rw [← rv.check, hc]) h₁, rw⟩
  | caseF _ hc _ ihe ih₂ =>
    intro σ' n hcl hσ
    simp only [Tm.closedAt, Bool.and_eq_true] at hcl
    obtain ⟨v', he, rv⟩ := ihe σ' n hcl.1.1 hσ
    obtain ⟨w', h₂, rw⟩ := ih₂ σ' n hcl.2 hσ
    exact ⟨w', .caseF he (by rw [← rv.check, hc]) h₂, rw⟩
  | prim _ _ hp iha ihb =>
    intro σ' n hc hσ
    simp only [Tm.closedAt, Bool.and_eq_true] at hc
    obtain ⟨A', ha, ra⟩ := iha σ' n hc.1 hσ
    obtain ⟨B', hb, rb⟩ := ihb σ' n hc.2 hσ
    exact ⟨_, .prim ha hb (by rw [Rel.primOp ra rb, hp]), .refl _⟩

/-- `Rel` is a bisimulation, hence included in extensional equality. -/
theorem Rel.ext {v w : D} (h : Rel v w) : Ext v w := by
  refine Ext.coind (R := Rel) ?_ h
  intro v w h
  cases h with
  | refl v =>
    cases v with
    | atom | int => rfl
    | pair => exact ⟨.refl _, .refl _⟩
    | clo => exact ⟨fun _ r h => ⟨r, h, .refl _⟩, fun _ r h => ⟨r, h, .refl _⟩⟩
    | set => exact ⟨fun a => ⟨a, .refl _⟩, fun b => ⟨b, .refl _⟩⟩
  | pair h₁ h₂ => exact ⟨h₁, h₂⟩
  | @clo σ σ' b n hb hσ =>
    have env : ∀ (u : D) (σ₁ σ₂ : Nat → PV), (∀ i, i < n → Rel (σ₁ i).emb (σ₂ i).emb) →
        ∀ i, i < n + 2 → Rel ((u ⊳ D.clo σ₁ b ⊳ embE σ₁) i) ((u ⊳ D.clo σ₂ b ⊳ embE σ₂) i) := by
      intro u σ₁ σ₂ h i hi
      match i with
      | 0 => exact .refl u
      | 1 => exact .clo n hb h
      | i + 2 => exact h i (by omega)
    refine ⟨fun u r hr => ?_, fun u r hr => ?_⟩
    · exact (Eval.rel hr _ (n + 2) hb (env u σ σ' hσ))
    · obtain ⟨r', h', e⟩ := Eval.rel hr _ (n + 2) hb (env u σ' σ fun i hi => (hσ i hi).symm)
      exact ⟨r', h', e.symm⟩

/-- A closed program has the same value, up to extensional equality, in every environment. -/
theorem closed_eval {t : Tm} (hc : t.closedAt 0 = true) {σ : Nat → D} {v : D} (h : Eval σ t v)
    (σ' : Nat → D) : ∃ v', Eval σ' t v' ∧ Ext v v' := by
  obtain ⟨v', h', r⟩ := Eval.rel h σ' 0 hc fun _ h => absurd h (Nat.not_lt_zero _)
  exact ⟨v', h', r.ext⟩

end STT
