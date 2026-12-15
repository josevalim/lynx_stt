import ProofSTT.Foundation.Hierarchy.Goals

/-! Structural, Boolean and product rules at an arbitrary rank. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Ty

inductive Order where
  | refl
  | top
  | bot
  | hyp (index : Nat)
  | trans (mid : Term)
  | cut (level : Nat) (x y : Term)
  | split (level : Nat) (x y : Term)
  | left
  | right
  | both
  | inl
  | inr
  | casesOf
  | neg
  | contra
  | disjoint
  | byCases (x : Term)
  | prod
  | arr
  | unique
  | empty (level : Nat) (x : Term)
  | replace (level : Nat) (body x y : Term)
  deriving Repr

namespace Order

def step (r : Order) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,Δ,i,a,b⟩ := g
  match r with
  | .refl => if a = b then some [] else none
  | .top => if b = Term.top then some [] else none
  | .bot => if a = Term.bot then some [] else none
  | .hyp n => if Δ[n]? = some ⟨i,a,b⟩ then some [] else none
  | .trans c => some [⟨Γ,Δ,i,a,c⟩,⟨Γ,Δ,i,c,b⟩]
  | .cut j x y => some [⟨Γ,Δ,j,x,y⟩,⟨Γ,⟨j,x,y⟩::Δ,i,a,b⟩]
  | .split j x y =>
    some [⟨Γ,⟨j,x,y⟩::Δ,i,a,b⟩,⟨j::Γ,extend Δ j (.diff x y),i,a.up,b.up⟩]
  | .left => match a with
    | .meet x _ => some [⟨Γ,Δ,i,x,b⟩]
    | _ => none
  | .right => match a with
    | .meet _ y => some [⟨Γ,Δ,i,y,b⟩]
    | _ => none
  | .both => match b with
    | .meet x y => some [⟨Γ,Δ,i,a,x⟩,⟨Γ,Δ,i,a,y⟩]
    | _ => none
  | .inl => match b with
    | .join x _ => some [⟨Γ,Δ,i,a,x⟩]
    | _ => none
  | .inr => match b with
    | .join _ y => some [⟨Γ,Δ,i,a,y⟩]
    | _ => none
  | .casesOf => match a with
    | .join x y => some [⟨Γ,Δ,i,x,b⟩,⟨Γ,Δ,i,y,b⟩]
    | _ => none
  | .neg => match a,b with
    | .neg x,.neg y => some [⟨Γ,Δ,i,y,x⟩]
    | _,_ => none
  | .contra => match b with
    | .bot => match a with
      | .meet x (.neg y) => some [⟨Γ,Δ,i,x,y⟩]
      | _ => none
    | _ => none
  | .disjoint => match b with
    | .neg y => some [⟨Γ,Δ,i,y,.neg a⟩]
    | _ => none
  | .byCases x => some [⟨Γ,Δ,i,.meet a x,b⟩,⟨Γ,Δ,i,.meet a (.neg x),b⟩]
  | .prod => match a,b with
    | .prod x y,.prod u v => some [⟨Γ,Δ,i,x,u⟩,⟨Γ,Δ,i,y,v⟩]
    | _,_ => none
  | .arr => match i,a,b with
    | 0,.arr x y,.arr u v => some [⟨Γ,Δ,0,u,x⟩,⟨Γ,Δ,0,y,v⟩]
    | _,_,_ => none
  | .unique => some [⟨Γ,Δ,0,truth,single i a⟩,⟨Γ,Δ,0,truth,single i b⟩,⟨Γ,Δ,i,b,a⟩]
  | .empty j x => some [⟨Γ,Δ,0,truth,single j x⟩,⟨Γ,Δ,j,x,.bot⟩]
  | .replace j t x y =>
    if t.valid (j::Γ) i ∧ a = t.inst x ∧ b = t.inst y then
      some [⟨Γ,Δ,j,x,y⟩,⟨Γ,Δ,j,y,x⟩] else none

theorem sound (r : Order) (g : Goal) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨Γ,Δ,i,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Δ at e
  change eval ρ i a ⊑ eval ρ i b
  cases r <;> simp only [step] at h
  case refl =>
    split at h <;> try contradiction
    subst b; exact Ty.refl _
  case top =>
    split at h <;> try contradiction
    subst b; exact fun _ _ z => z
  case bot =>
    split at h <;> try contradiction
    subst a; exact fun _ z => False.elim z
  case hyp n =>
    split at h <;> try contradiction
    exact e ⟨i,a,b⟩ (List.mem_of_getElem? ‹Δ[n]? = some ⟨i,a,b⟩›)
  case trans c =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact Ty.trans (p _ e) (q _ e)
  case cut j x y =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact q _ (e.cons (p _ e))
  case split j x y =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    by_cases c : eval ρ j x ⊑ eval ρ j y
    · exact p _ (e.cons c)
    · rw [Ty.sub_iff_empty] at c
      have m : ∃ v, eval ρ j (diff x y) v :=
        Classical.byContradiction fun n => c (fun v k => n ⟨v,k⟩)
      obtain ⟨v,u⟩ := m
      have k := q _ (e.extend u)
      simpa only [eval_up] using k
  case left =>
    split at h <;> try contradiction
    exact fun v m => (solved_one ..).mp h ρ e v m.1
  case right =>
    split at h <;> try contradiction
    exact fun v m => (solved_one ..).mp h ρ e v m.2
  case both =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact fun v m => ⟨p _ e v m,q _ e v m⟩
  case inl =>
    split at h <;> try contradiction
    exact fun v m => .inl ((solved_one ..).mp h ρ e v m)
  case inr =>
    split at h <;> try contradiction
    exact fun v m => .inr ((solved_one ..).mp h ρ e v m)
  case casesOf =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact fun v m => Or.elim m (p _ e v) (q _ e v)
  case neg =>
    split at h <;> try contradiction
    exact fun v n m => n ((solved_one ..).mp h _ e v m)
  case contra =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact fun v m => m.2 ((solved_one ..).mp h _ e v m.1)
  case disjoint =>
    split at h <;> try contradiction
    exact fun v n m => (solved_one ..).mp h _ e v m n
  case byCases x =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    intro v m
    by_cases u : eval ρ i x v
    · exact p _ e v ⟨m,u⟩
    · exact q _ e v ⟨m,u⟩
  case prod =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rintro z ⟨x,y,k,u,v⟩
    exact ⟨x,y,k,p _ e _ u,q _ e _ v⟩
  case arr =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact ordinary.mono (p _ e) (q _ e)
  case unique =>
    obtain ⟨p,q,d⟩ := (solved_three ..).mp h
    obtain ⟨x,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨y,r⟩ := (holds_single ..).mp (Goal.fact q e)
    have k : eval ρ i b ⊑ eval ρ i a := d _ e
    rw [l,r,one_le] at k
    rw [l,r,show y = x from k]
    exact Ty.refl _
  case empty =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨_,_,u⟩ := Goal.witness p q e
    exact False.elim u
  case replace j t x y =>
    split at h <;> try contradiction
    obtain ⟨s,rfl,rfl⟩ := ‹t.valid (j::Γ) i ∧ a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rw [eval_inst _ s,eval_inst _ s,Ty.ext (p _ e) (q _ e)]
    exact Ty.refl _

end Order
end ProofSTT.Foundation.Hierarchy
