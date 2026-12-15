import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Order

/-! Indexed and type binders. Substitution acts on the witnesses,
and is lifted under binders introduced while replaying the proof. -/
namespace ProofSTT.Foundation.Hierarchy.Instantiation
open Term

variable {Γ Θ : Scope} {Δ Ξ : Context} {m : Change}

theorem Fits.one (f : Fits m Γ Δ Θ Ξ) (i : Nat) (a b : Term) :
    Stack [m] [⟨Γ,Δ,i,a,b⟩] [⟨Θ,Ξ,i,a.bind m.σ,b.bind m.σ⟩] := .cons f .nil

theorem Fits.push (f : Fits m Γ Δ Θ Ξ) (i : Nat) (a b : Term) {ms gs hs} (w : Stack ms gs hs) :
    Stack (m::ms) (⟨Γ,Δ,i,a,b⟩::gs) (⟨Θ,Ξ,i,a.bind m.σ,b.bind m.σ⟩::hs) := .cons f w

namespace Change
variable (m : Change)

def binder : Binder → Binder
  | .unionR x => .unionR (x.bind m.σ)
  | .interL x => .interL (x.bind m.σ)
  | .allL x => .allL (x.bind m.σ)
  | .exR x => .exR (x.bind m.σ)
  | r => r

def binderKids : Binder → List Change
  | .value | .interR | .unionL => [m.extend]
  | .unionMono => [m,m.extend]
  | .unionR _ | .interL _ => [m,m,m]
  | .allR | .exL => [m.lift]
  | .allL _ | .exR _ => [m]

theorem binder_ok (r : Binder) :
    Preserves m r.step (m.binder r).step (m.binderKids r) := by
  intro Γ Δ Θ Ξ i a b gs f h
  cases r <;> simp only [Binder.step] at h
  case value =>
    cases h
    have e := (f.extend i a).one i (.var 0) b.up
    simp only [extend,cons,lift,bind_up] at e
    exact ⟨_,rfl,e⟩
  case unionL =>
    split at h <;> try contradiction
    rename_i j c d; cases h
    have e := (f.extend j c).one i d b.up
    simp only [extend,cons,lift,bind_up] at e
    exact ⟨_,rfl,e⟩
  case interR =>
    split at h <;> try contradiction
    rename_i j c d; cases h
    have e := (f.extend j c).one i a.up d
    simp only [extend,cons,lift,bind_up] at e
    exact ⟨_,rfl,e⟩
  case unionMono =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i j c d k u v eq; subst k; cases h
    refine ⟨_,?_,f.push j c u ((f.extend j c).one i d v)⟩
    simp [binder,Binder.step,Term.bind,extend,cons,lift]
  case unionR x =>
    split at h <;> try contradiction
    rename_i j c d; cases h
    have e := f.push 0 truth (single j x) (f.push j x c (f.one i a (d.inst x)))
    simp only [bind_single,bind_inst] at e
    exact ⟨_,rfl,e⟩
  case interL x =>
    split at h <;> try contradiction
    rename_i j c d; cases h
    have e := f.push 0 truth (single j x) (f.push j x c (f.one i (d.inst x) b))
    simp only [bind_single,bind_inst] at e
    exact ⟨_,rfl,e⟩
  case allR =>
    split at h <;> try contradiction
    rename_i j d; cases h
    have e := (f.lift j).one i a.up d
    simp only [lift,bind_up] at e
    exact ⟨_,rfl,e⟩
  case exL =>
    split at h <;> try contradiction
    rename_i j d; cases h
    have e := (f.lift j).one i d b.up
    simp only [lift,bind_up] at e
    exact ⟨_,rfl,e⟩
  case allL x =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i j d s; cases h
    refine ⟨_,?_,f.one i (d.inst x) b⟩
    simp [binder,Binder.step,Term.bind,bind_inst,f.term s]
  case exR x =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i j d s; cases h
    refine ⟨_,?_,f.one i a (d.inst x)⟩
    simp [binder,Binder.step,Term.bind,bind_inst,f.term s]

end Change
end ProofSTT.Foundation.Hierarchy.Instantiation
