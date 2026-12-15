import STT.Ext

/-!
# Equality is a congruence for evaluation

Programs respect extensional equality: evaluating in an environment of equal values gives an
equal result (`Eval.congr`), and applying a function to equal arguments gives equal results
(`Apply.congr`). Proven by Howe's method: the closure `How` of `Ext` under the value
constructors is preserved by evaluation (`Eval.how`), and its symmetric part is a bisimulation.
-/

namespace STT

theorem primOp_data {p : Prim} {A B w : D} (h : primOp p A B = some w) :
    A.isData = true ∧ B.isData = true ∧ w.isData = true := by
  cases p <;> cases A <;> cases B <;> simp_all [primOp, D.isData, D.ofBool] <;>
    (obtain ⟨_, rfl⟩ := h; simp [D.isData])

theorem Ext.data {v w : D} (e : Ext v w) (hd : v.isData = true) : w = v := by
  induction v generalizing w with
  | atom a => exact Ext.atom_iff.1 e
  | int n => exact Ext.int_iff.1 e
  | pair a b iha ihb =>
    simp only [D.isData, Bool.and_eq_true] at hd
    obtain ⟨c, d, rfl, e₁, e₂⟩ := Ext.pair_inv e
    rw [iha e₁ hd.1, ihb e₂ hd.2]
  | clo => simp [D.isData] at hd
  | set => simp [D.isData] at hd

theorem Ext.check {v w : D} (e : Ext v w) (t : Test) : t.check v = t.check w := by
  induction t generalizing v w with
  | or s t ihs iht => simp [Test.check, ihs e, iht e]
  | not t ih => simp [Test.check, ih e]
  | prod s t ihs iht =>
    cases v with
    | pair a b =>
      obtain ⟨c, d, rfl, e₁, e₂⟩ := Ext.pair_inv e
      simp [Test.check, ihs e₁, iht e₂]
    | atom => rw [Ext.atom_iff.1 e]
    | int => rw [Ext.int_iff.1 e]
    | clo => obtain ⟨_, _, rfl⟩ := Ext.clo_inv e; rfl
    | set => obtain ⟨_, _, rfl, -⟩ := Ext.set_inv e; rfl
  | _ =>
    cases v with
    | pair a b => obtain ⟨c, d, rfl, -⟩ := Ext.pair_inv e; rfl
    | atom => rw [Ext.atom_iff.1 e]
    | int => rw [Ext.int_iff.1 e]
    | clo => obtain ⟨_, _, rfl⟩ := Ext.clo_inv e; rfl
    | set => obtain ⟨_, _, rfl, -⟩ := Ext.set_inv e; rfl

/-- Howe's closure of `Ext`: the value constructors applied to related parts, then `Ext`. -/
inductive How : D → D → Prop
  | atom {a : String} {v' : D} : Ext (.atom a) v' → How (.atom a) v'
  | int {n : Int} {v' : D} : Ext (.int n) v' → How (.int n) v'
  | pair {a b a₀ b₀ v' : D} : How a a₀ → How b b₀ → Ext (.pair a₀ b₀) v' → How (.pair a b) v'
  | clo {σ σ₀ : Nat → PV} {b : Tm} {v' : D} : (∀ i, How (σ i).emb (σ₀ i).emb) → Ext (.clo σ₀ b) v' →
      How (.clo σ b) v'
  | set {α : Type} {f : α → D} {v' : D} : Ext (.set α f) v' → How (.set α f) v'

namespace How

theorem reflPV : ∀ p : PV, How p.emb p.emb
  | .atom _ => .atom (Ext.refl _)
  | .int _ => .int (Ext.refl _)
  | .pair a b => .pair (reflPV a) (reflPV b) (Ext.refl _)
  | .clo σ _ => .clo (fun i => reflPV (σ i)) (Ext.refl _)

theorem refl : ∀ v : D, How v v
  | .atom _ => .atom (Ext.refl _)
  | .int _ => .int (Ext.refl _)
  | .pair a b => .pair (refl a) (refl b) (Ext.refl _)
  | .clo σ _ => .clo (fun i => reflPV (σ i)) (Ext.refl _)
  | .set _ _ => .set (Ext.refl _)

theorem ext_right {v v' w : D} (h : How v v') (e : Ext v' w) : How v w := by
  cases h with
  | atom e' => exact .atom (e'.trans e)
  | int e' => exact .int (e'.trans e)
  | pair h₁ h₂ e' => exact .pair h₁ h₂ (e'.trans e)
  | clo h e' => exact .clo h (e'.trans e)
  | set e' => exact .set (e'.trans e)

theorem of_ext {v w : D} (e : Ext v w) : How v w := (refl v).ext_right e

theorem pair_inv {a b z : D} (h : How (.pair a b) z) : ∃ c d, z = .pair c d ∧ How a c ∧ How b d := by
  cases h with
  | pair h₁ h₂ e =>
    obtain ⟨c, d, rfl, e₁, e₂⟩ := Ext.pair_inv e
    exact ⟨c, d, rfl, h₁.ext_right e₁, h₂.ext_right e₂⟩

theorem check {v v' : D} (h : How v v') (t : Test) : t.check v = t.check v' := by
  induction h generalizing t with
  | atom e => exact Ext.check e t
  | int e => exact Ext.check e t
  | set e => exact Ext.check e t
  | clo _ e _ =>
    rw [← Ext.check e t]
    induction t with
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl
  | pair _ _ e ih₁ ih₂ =>
    rw [← Ext.check e t]
    induction t with
    | prod s t => simp [Test.check, ih₁ s, ih₂ t]
    | or s t ihs iht => simp [Test.check, ihs, iht]
    | not t ih => simp [Test.check, ih]
    | _ => rfl

theorem data {v v' : D} (h : How v v') (hd : v.isData = true) : v' = v := by
  induction h with
  | atom e => exact Ext.atom_iff.1 e
  | int e => exact Ext.int_iff.1 e
  | pair _ _ e ih₁ ih₂ =>
    simp only [D.isData, Bool.and_eq_true] at hd
    rw [ih₁ hd.1, ih₂ hd.2] at e
    exact Ext.data e (by simp [D.isData, hd.1, hd.2])
  | clo => simp [D.isData] at hd
  | set => simp [D.isData] at hd

end How

/-- Taking the program part preserves `How`. -/
theorem How.toPV : ∀ (v v' : D), How v v' → How v.toPV.emb v'.toPV.emb := by
  intro v
  induction v with
  | atom a => intro v' h; cases h with | atom e => rw [Ext.atom_iff.1 e]; exact How.refl _
  | int n => intro v' h; cases h with | int e => rw [Ext.int_iff.1 e]; exact How.refl _
  | pair a b iha ihb =>
    intro v' h
    obtain ⟨c, d, rfl, k₁, k₂⟩ := h.pair_inv
    exact .pair (iha _ k₁) (ihb _ k₂) (Ext.refl _)
  | clo σ b =>
    intro v' h
    obtain ⟨τ, c, rfl⟩ : ∃ τ c, v' = .clo τ c := by cases h with | clo _ e => exact Ext.clo_inv e
    exact h
  | set α f =>
    intro v' h
    cases h with
    | set e => obtain ⟨_, _, rfl, -⟩ := Ext.set_inv e; exact How.refl _

/-- **Howe's key lemma.** Evaluation preserves `How`. -/
theorem Eval.how {σ : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) :
    ∀ σ', (∀ i, How (σ i) (σ' i)) → ∃ v', Eval σ' t v' ∧ How v v' := by
  induction h with
  | var σ i => intro σ' hσ; exact ⟨_, .var σ' i, hσ i⟩
  | atom σ a => intro σ' _; exact ⟨_, .atom σ' a, How.refl _⟩
  | int σ n => intro σ' _; exact ⟨_, .int σ' n, How.refl _⟩
  | pair _ _ iha ihb =>
    intro σ' hσ
    obtain ⟨v', ha, hv⟩ := iha σ' hσ
    obtain ⟨w', hb, hw⟩ := ihb σ' hσ
    exact ⟨_, .pair ha hb, .pair hv hw (Ext.refl _)⟩
  | fst _ ih =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ih σ' hσ
    obtain ⟨c, d, rfl, h₁, _⟩ := hs.pair_inv
    exact ⟨c, .fst hz, h₁⟩
  | snd _ ih =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ih σ' hσ
    obtain ⟨c, d, rfl, _, h₂⟩ := hs.pair_inv
    exact ⟨d, .snd hz, h₂⟩
  | fix σ b => intro σ' hσ; exact ⟨_, .fix σ' b, .clo (fun i => How.toPV _ _ (hσ i)) (Ext.refl _)⟩
  | app _ _ _ ihf iha ihb =>
    intro σ' hσ
    obtain ⟨z, hz, hs⟩ := ihf σ' hσ
    cases hs with
    | clo hτ ez =>
      obtain ⟨u', hu, hsu⟩ := iha σ' hσ
      obtain ⟨w₀, hw₀, hsw⟩ := ihb (u' ⊳ .clo _ _ ⊳ _) (by
        intro i; rcases i with _ | _ | i
        · exact hsu
        · exact .clo hτ (Ext.refl _)
        · exact hτ i)
      obtain ⟨r, hr, er⟩ := Ext.apply ez hw₀
      obtain ⟨τ', c, rfl⟩ := Ext.clo_inv ez
      exact ⟨r, .app hz hu hr, hsw.ext_right er⟩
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
    obtain ⟨dA, dB, _⟩ := primOp_data hp
    obtain rfl := hA.data dA
    obtain rfl := hB.data dB
    exact ⟨_, .prim ha hb hp, How.refl _⟩

theorem Apply.how {f f' u u' w : D} (h : Apply f u w) (hf : How f f') (hu : How u u') :
    ∃ w', Apply f' u' w' ∧ How w w' := by
  cases f with
  | clo τ b =>
    cases hf with
    | clo hτ e =>
      obtain ⟨w₀, hw₀, hs⟩ := Eval.how (σ := u ⊳ .clo τ b ⊳ embE τ) h (u' ⊳ .clo _ b ⊳ _) (by
        intro i; rcases i with _ | _ | i
        · exact hu
        · exact .clo hτ (Ext.refl _)
        · exact hτ i)
      obtain ⟨r, hr, er⟩ := Ext.apply e hw₀
      exact ⟨r, hr, hs.ext_right er⟩
  | _ => exact h.elim

/-- The symmetric part of `How` is a bisimulation, so it is contained in `Ext`. -/
theorem How.ext {v v' : D} (h₁ : How v v') (h₂ : How v' v) : Ext v v' := by
  refine Ext.coind (R := fun a b => How a b ∧ How b a) ?_ ⟨h₁, h₂⟩
  have hE : ∀ a b, Ext a b → How a b ∧ How b a := fun a b e => ⟨How.of_ext e, How.of_ext e.symm⟩
  rintro a b ⟨h₁, h₂⟩
  cases a with
  | atom x => cases h₁ with | atom e => exact Step.mono hE _ _ (Ext.step e)
  | int n => cases h₁ with | int e => exact Step.mono hE _ _ (Ext.step e)
  | set α f => cases h₁ with | set e => exact Step.mono hE _ _ (Ext.step e)
  | pair a₁ a₂ =>
    obtain ⟨c, d, rfl, k₁, k₂⟩ := h₁.pair_inv
    obtain ⟨c', d', he, k₁', k₂'⟩ := h₂.pair_inv
    cases he
    exact ⟨⟨k₁, k₁'⟩, ⟨k₂, k₂'⟩⟩
  | clo σ x =>
    have hb : ∃ τ y, b = .clo τ y := by
      cases h₁ with | clo _ e => exact Ext.clo_inv e
    obtain ⟨τ, y, rfl⟩ := hb
    constructor
    · intro u w hw
      obtain ⟨w', hw', k⟩ := Apply.how hw h₁ (How.refl u)
      obtain ⟨w'', hw'', k'⟩ := Apply.how hw' h₂ (How.refl u)
      cases Apply.det hw hw''
      exact ⟨w', hw', k, k'⟩
    · intro u w' hw'
      obtain ⟨w, hw, k⟩ := Apply.how hw' h₂ (How.refl u)
      obtain ⟨w'', hw'', k'⟩ := Apply.how hw h₁ (How.refl u)
      cases Apply.det hw' hw''
      exact ⟨w, hw, k', k⟩

/-- **Evaluation respects equality of environments.** -/
theorem Eval.congr {σ σ' : Nat → D} {t : Tm} {v : D} (h : Eval σ t v) (hσ : ∀ i, Ext (σ i) (σ' i)) :
    ∃ v', Eval σ' t v' ∧ Ext v v' := by
  obtain ⟨v', h', k⟩ := Eval.how h σ' fun i => How.of_ext (hσ i)
  obtain ⟨v'', h'', k'⟩ := Eval.how h' σ fun i => How.of_ext (hσ i).symm
  cases h.det h''
  exact ⟨v', h', How.ext k k'⟩

/-- **Application respects equality of function and argument.** -/
theorem Apply.congr {f f' u u' w : D} (h : Apply f u w) (ef : Ext f f') (eu : Ext u u') :
    ∃ w', Apply f' u' w' ∧ Ext w w' := by
  obtain ⟨w', h', k⟩ := Apply.how h (How.of_ext ef) (How.of_ext eu)
  obtain ⟨w'', h'', k'⟩ := Apply.how h' (How.of_ext ef.symm) (How.of_ext eu.symm)
  cases Apply.det h h''
  exact ⟨w', h', How.ext k k'⟩

end STT
