import ProofSTT.Foundation.Omega.Goals

/-! Introduction, elimination and covariance for indexed unions. A fresh
value is represented by a fresh set variable with two local facts. The
dual indexed intersection has the corresponding reversed rules. -/
namespace ProofSTT.Foundation.Omega.Check
open Ty Term

inductive Binder where
  | value
  | unpack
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
  let ⟨n,Γ,a,b⟩ := g
  match r with
  | .value => some [⟨n+1,extend Γ a,.var 0,b.up⟩]
  | .unpack => match a with
    | .prod x y => some [⟨n+2,extend (extend Γ x) y.up,.prod (.var 1) (.var 0),b.up.up⟩]
    | _ => none
  | .unionL => match a with
    | .iUnion c d => some [⟨n+1,extend Γ c,d,b.up⟩]
    | _ => none
  | .unionR x => match b with
    | .iUnion c d => some [⟨n,Γ,truth,single x⟩,⟨n,Γ,x,c⟩,⟨n,Γ,a,d.inst x⟩]
    | _ => none
  | .unionMono => match a,b with
    | .iUnion x y,.iUnion u v => some [⟨n,Γ,x,u⟩,⟨n+1,extend Γ x,y,v⟩]
    | _,_ => none
  | .interL x => match a with
    | .neg (.iUnion c (.neg d)) => some [⟨n,Γ,truth,single x⟩,⟨n,Γ,x,c⟩,⟨n,Γ,d.inst x,b⟩]
    | _ => none
  | .interR => match b with
    | .neg (.iUnion c (.neg d)) => some [⟨n+1,extend Γ c,a.up,d⟩]
    | _ => none
  | .allL x => match a with
    | .all d => if x.valid n then some [⟨n,Γ,d.inst x,b⟩] else none
    | _ => none
  | .allR => match b with
    | .all d => some [⟨n+1,liftCtx Γ,a.up,d⟩]
    | _ => none
  | .exL => match a with
    | .neg (.all (.neg d)) => some [⟨n+1,liftCtx Γ,d,b.up⟩]
    | _ => none
  | .exR x => match b with
    | .neg (.all (.neg d)) => if x.valid n then some [⟨n,Γ,a,d.inst x⟩] else none
    | _ => none

theorem sound (r : Binder) (g : Goal) (h : Solved (r.step g)) :
    g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Γ at e
  change eval ρ a ⊑ eval ρ b
  cases r <;> simp only [step] at h
  case value =>
    intro v m
    rw [← eval_up ρ (one v) b]
    exact (solved_one ..).mp h _ (e.extend m) v rfl
  case unpack =>
    split at h <;> try contradiction
    rename_i x y
    intro v k
    cases v <;> try contradiction
    rename_i u w
    have right : eval (push (one u) ρ) y.up w := by rw [eval_up]; exact k.2
    have ctx := (e.extend (a := x) (v := u) k.1).extend right
    rw [← eval_up ρ (one u) b,← eval_up _ (one w) b.up]
    exact (solved_one ..).mp h _ ctx (.pair u w) ⟨rfl,rfl⟩
  case unionL =>
    split at h <;> try contradiction
    rintro v ⟨x,m,k⟩
    rw [← eval_up ρ (one x) b]
    exact (solved_one ..).mp h _ (e.extend m) v k
  case unionR x =>
    split at h <;> try contradiction
    obtain ⟨s,u,k⟩ := (solved_three ..).mp h
    obtain ⟨v,l,m⟩ := Goal.witness s u e
    intro w t
    refine ⟨v,m,?_⟩
    have d := k _ e w t
    simp only [eval_inst,l] at d
    exact d
  case unionMono =>
    split at h <;> try contradiction
    obtain ⟨u,k⟩ := (solved_two ..).mp h
    rintro v ⟨x,m,t⟩
    exact ⟨x,u ρ e x m,k _ (e.extend m) v t⟩
  case interL x =>
    split at h <;> try contradiction
    obtain ⟨s,u,k⟩ := (solved_three ..).mp h
    obtain ⟨v,l,m⟩ := Goal.witness s u e
    intro w t
    apply k ρ e w
    simp only [eval_inst,l]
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
    simp only [eval_inst]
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
    rw [← eval_up ρ X b]
    exact (solved_one ..).mp h _ (e.lift X) w p
  case exR x =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    intro w t
    apply (eval_ex ..).mpr
    refine ⟨eval ρ x,?_⟩
    have d := (solved_one ..).mp h ρ e w t
    simp only [eval_inst] at d
    exact d

end Binder
end ProofSTT.Foundation.Omega.Check
