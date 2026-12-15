import ProofSTT.Foundation.Visibility.Proof

/-! A domain certificate selects the translation algorithm. Neither the
compiler nor the proof kernel needs to decide semantic emptiness. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Compiler
open T

def inferCase : T → T → Option (Case × T)
  | a, .bot => some (.empty,a)
  | _, .iUnion (.meet a _) _ => some (.wide,a)
  | _, .meet (.meet _ (.neg (.iUnion (.meet a _) _))) _ => some (.nil,a)
  | _, _ => none

theorem infer_subject (d : Case) (a : T) :
    inferCase (d.subject a).1 (d.subject a).2 = some (d,a) := by cases d <;> rfl

def Evidence (b : Bundle) (d : Case) (a : T) :=
  b.check = true ∧ a.scopedAt 0 = true ∧ (b.main.lhs,b.main.rhs) = d.subject a

instance (b : Bundle) (d : Case) (a : T) : Decidable (Evidence b d a) := by
  unfold Evidence; infer_instance

variable {b c : Bundle} {d : Case} {a : T}

def Evidence.proof (h : Evidence b d a) :
    D (Bundle.context b.prior) truth (eqv (totality a) (d.run a)) := by
  apply D.totalCase d a
  rw [← h.2.2]
  exact Certificate.derivation (c := b.main) (Bool.and_eq_true_iff.mp h.1).2

def Evidence.result (h : Evidence b d a) : Bundle :=
  ⟨b.prior,⟨truth,eqv (totality a) (d.run a),h.proof.code⟩⟩

theorem Evidence.checked (h : Evidence b d a) : h.result.check := by
  have p := h.proof.proves [] []
  rw [List.append_nil] at p
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h.1).1,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,?_⟩,p⟩⟩
  have st : (totality a).scopedAt 0 := scope_total h.2.1 rfl
  change (eqv (totality a) (d.run a)).scopedAt 0
  simp [eqv,inc,notP,diff,squash,truth,T.nil,scopedAt,st,(d.syntax h.2.1).2]

theorem Evidence.correct (h : Evidence b d a) (ρ : Model) :
    (totality a).den ρ = (d.run a).den ρ :=
  (holds_eqv ordinary ρ (totality a) (d.run a)).mp (Bundle.sound h.checked ρ .nil rfl)

theorem Evidence.accepts (h : Evidence b d a) (ρ : Model) : d.accepts (a.den ρ) :=
  (d.correct_iff ρ a).mp (h.correct ρ).symm

def convert (b : Bundle) : Option Bundle :=
  match inferCase b.main.lhs b.main.rhs with
  | none => none
  | some (d,a) => if h : Evidence b d a then some h.result else none

theorem Evidence.converts (h : Evidence b d a) : convert b = some h.result := by
  have e : inferCase b.main.lhs b.main.rhs = some (d,a) := by
    rw [show b.main.lhs = _ from congrArg Prod.fst h.2.2,
        show b.main.rhs = _ from congrArg Prod.snd h.2.2]
    exact infer_subject d a
  simp [convert,e,h]

theorem converted (h : convert b = some c) :
    c.check ∧ c.prior = b.prior ∧ ∃ d a, Evidence b d a ∧
      c.main.lhs = truth ∧ c.main.rhs = eqv (totality a) (d.run a) ∧
      plain (d.run a) ∧ (d.run a).scopedAt 0 ∧
      ∀ ρ, (totality a).den ρ = (d.run a).den ρ := by
  unfold convert at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i e
  cases h
  exact ⟨e.checked,rfl,_,_,e,rfl,rfl,(Case.syntax _ e.2.1).1,
    (Case.syntax _ e.2.1).2,e.correct⟩

theorem convert_iff (b : Bundle) : (convert b).isSome ↔ ∃ d a, Evidence b d a := by
  constructor
  · intro h
    obtain ⟨c,m⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,_,d,a,e,_⟩ := converted m
    exact ⟨d,a,e⟩
  · rintro ⟨d,a,e⟩
    rw [e.converts]; rfl

end ProofSTT.Foundation.Boundary.Visibility.Compiler
