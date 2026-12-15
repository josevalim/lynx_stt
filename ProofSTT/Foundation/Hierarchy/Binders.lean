import ProofSTT.Foundation.Hierarchy.Goals

/-! Indexed unions, their duals, and full type quantification. The
instantiation rules check the level even for an unused witness. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

inductive Binder where
  | value
  | unionL
  | unionR (witness : Term)
  | unionMono
  | interL (witness : Term)
  | interR
  | allL (arg : Term)
  | allR
  | exL
  | exR (arg : Term)
  deriving Repr

namespace Binder

def step (r : Binder) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,Δ,i,a,b⟩ := g
  match r with
  | .value => some [⟨i::Γ,extend Δ i a,i,.var 0,b.up⟩]
  | .unionL => match a with
    | .iUnion j c d => some [⟨j::Γ,extend Δ j c,i,d,b.up⟩]
    | _ => none
  | .unionR x => match b with
    | .iUnion j c d =>
      some [⟨Γ,Δ,0,truth,single j x⟩,⟨Γ,Δ,j,x,c⟩,⟨Γ,Δ,i,a,d.inst x⟩]
    | _ => none
  | .unionMono => match a,b with
    | .iUnion j x y,.iUnion k u v =>
      if j = k then some [⟨Γ,Δ,j,x,u⟩,⟨j::Γ,extend Δ j x,i,y,v⟩] else none
    | _,_ => none
  | .interL x => match a with
    | .neg (.iUnion j c (.neg d)) =>
      some [⟨Γ,Δ,0,truth,single j x⟩,⟨Γ,Δ,j,x,c⟩,⟨Γ,Δ,i,d.inst x,b⟩]
    | _ => none
  | .interR => match b with
    | .neg (.iUnion j c (.neg d)) => some [⟨j::Γ,extend Δ j c,i,a.up,d⟩]
    | _ => none
  | .allL x => match a with
    | .all j d => if x.valid Γ j then some [⟨Γ,Δ,i,d.inst x,b⟩] else none
    | _ => none
  | .allR => match b with
    | .all j d => some [⟨j::Γ,liftCtx Δ,i,a.up,d⟩]
    | _ => none
  | .exL => match a with
    | .neg (.all j (.neg d)) => some [⟨j::Γ,liftCtx Δ,i,d,b.up⟩]
    | _ => none
  | .exR x => match b with
    | .neg (.all j (.neg d)) => if x.valid Γ j then some [⟨Γ,Δ,i,a,d.inst x⟩] else none
    | _ => none

theorem sound (r : Binder) (g : Goal) (s : g.sorted) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨Γ,Δ,i,a,b⟩ := g
  simp only [Goal.sorted,Bool.and_eq_true] at s
  obtain ⟨⟨sa,sb⟩,_⟩ := s
  intro ρ e
  change Satisfies ρ Δ at e
  change eval ρ i a ⊑ eval ρ i b
  cases r <;> simp only [step] at h
  case value =>
    intro v m
    rw [← eval_up ρ i b (one v)]
    exact (solved_one ..).mp h _ (e.extend m) v (by simp; rfl)
  case unionL =>
    split at h <;> try contradiction
    rintro v ⟨x,m,k⟩
    rw [← eval_up ρ i b (one x)]
    exact (solved_one ..).mp h _ (e.extend m) v k
  case unionR x =>
    split at h <;> try contradiction
    obtain ⟨s,u,k⟩ := (solved_three ..).mp h
    obtain ⟨v,l,m⟩ := Goal.witness s u e
    intro w t
    refine ⟨v,m,?_⟩
    have d := k _ e w t
    simp only [valid,Bool.and_eq_true] at sb
    simpa only [eval_inst _ sb.2,l] using d
  case unionMono =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i j x y k u v eq
    subst k
    obtain ⟨d,w⟩ := (solved_two ..).mp h
    rintro z ⟨a,m,t⟩
    exact ⟨a,d _ e a m,w _ (e.extend m) z t⟩
  case interL x =>
    split at h <;> try contradiction
    obtain ⟨s,u,k⟩ := (solved_three ..).mp h
    obtain ⟨v,l,m⟩ := Goal.witness s u e
    intro w t
    apply k ρ e w
    simp only [valid,Bool.and_eq_true] at sa
    simp only [eval_inst _ sa.2,l]
    exact (eval_inter ..).mp t v m
  case interR =>
    split at h <;> try contradiction
    intro w t
    apply (eval_inter ..).mpr
    intro x m
    apply (solved_one ..).mp h _ (e.extend m) w
    simpa only [eval_up] using t
  case allL x =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    intro w t
    apply (solved_one ..).mp h ρ e w
    simp only [valid] at sa
    simp only [eval_inst _ sa]
    exact t _
  case allR =>
    split at h <;> try contradiction
    intro w t X
    apply (solved_one ..).mp h _ (e.lift X) w
    simpa only [eval_up] using t
  case exL =>
    split at h <;> try contradiction
    intro w t
    obtain ⟨X,p⟩ := (eval_ex ..).mp t
    rw [← eval_up ρ i b X]
    exact (solved_one ..).mp h _ (e.lift X) w p
  case exR x =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    intro w t
    apply (eval_ex ..).mpr
    rename_i j d _
    refine ⟨eval ρ j x,?_⟩
    simp only [valid] at sb
    have m := (solved_one ..).mp h ρ e w t
    simpa only [eval_inst _ sb] using m

end Binder
end ProofSTT.Foundation.Hierarchy
