import ProofSTT.Foundation.Omega.Goals

/-!
Structural, Boolean and product rules for inclusions. The split rule
either adds a proved inclusion locally or introduces an actual member of
its difference as a fresh singleton. This is classical case analysis.
No rule decides the truth of an arbitrary inclusion.
-/
namespace ProofSTT.Foundation.Omega.Check
open Ty

inductive Order where
  | refl
  | top
  | bot
  | hyp (index : Nat)
  | trans (mid : Term)
  | cut (x y : Term)
  | split (x y : Term)
  | left
  | right
  | both
  | inl
  | inr
  | casesOf
  | neg
  | exclude
  | disjoint
  | arr
  | prod
  | prodApart (first : Bool)
  | pairL
  | pairR
  | apart
  | literal (v : Val)
  | paired (x y : Term)
  | unique
  | empty (x : Term)
  | replace (body x y : Term)
  deriving Repr

namespace Order
open Term

def step (r : Order) (g : Goal) : Option (List Goal) :=
  let ⟨n,Γ,a,b⟩ := g
  match r with
  | .refl => if a = b then some [] else none
  | .top => if b = Term.top then some [] else none
  | .bot => if a = Term.bot then some [] else none
  | .hyp i => if Γ[i]? = some (a,b) then some [] else none
  | .trans c => some [⟨n,Γ,a,c⟩,⟨n,Γ,c,b⟩]
  | .cut x y => some [⟨n,Γ,x,y⟩,⟨n,(x,y)::Γ,a,b⟩]
  | .split x y => some [⟨n,(x,y)::Γ,a,b⟩,⟨n+1,extend Γ (.diff x y),a.up,b.up⟩]
  | .left => match a with
    | .meet x _ => some [⟨n,Γ,x,b⟩]
    | _ => none
  | .right => match a with
    | .meet _ y => some [⟨n,Γ,y,b⟩]
    | _ => none
  | .both => match b with
    | .meet x y => some [⟨n,Γ,a,x⟩,⟨n,Γ,a,y⟩]
    | _ => none
  | .inl => match b with
    | .join x _ => some [⟨n,Γ,a,x⟩]
    | _ => none
  | .inr => match b with
    | .join _ y => some [⟨n,Γ,a,y⟩]
    | _ => none
  | .casesOf => match a with
    | .join x y => some [⟨n,Γ,x,b⟩,⟨n,Γ,y,b⟩]
    | _ => none
  | .neg => match a,b with
    | .neg x,.neg y => some [⟨n,Γ,y,x⟩]
    | _,_ => none
  | .exclude => match a with
    | .neg x => some [⟨n,Γ,Term.top,x⟩]
    | _ => none
  | .disjoint => match b with
    | .neg y => some [⟨n,Γ,y,.neg a⟩]
    | _ => none
  | .arr => match a,b with
    | .arr x y,.arr u v => some [⟨n,Γ,u,x⟩,⟨n,Γ,y,v⟩]
    | _,_ => none
  | .prod => match a,b with
    | .prod x y,.prod u v => some [⟨n,Γ,x,u⟩,⟨n,Γ,y,v⟩]
    | _,_ => none
  | .prodApart first => match a,b with
    | .prod x y,.neg (.prod u v) =>
      if first then some [⟨n,Γ,x,.neg u⟩] else some [⟨n,Γ,y,.neg v⟩]
    | _,_ => none
  | .pairL => match a with
    | .lit (.cons x y) => some [⟨n,Γ,.prod (.lit x) (.lit y),b⟩]
    | _ => none
  | .pairR => match b with
    | .lit (.cons x y) => some [⟨n,Γ,a,.prod (.lit x) (.lit y)⟩]
    | _ => none
  | .apart => match a,b with
    | .lit x,.neg (.lit y) => if x = y then none else some []
    | .lit x,.neg (.prod _ _) => match x with
      | .cons _ _ => none
      | _ => some []
    | _,_ => none
  | .literal v => if a = truth ∧ b = single (.lit v) then some [] else none
  | .paired x y =>
    if a = truth ∧ b = single (.prod x y) then
      some [⟨n,Γ,truth,single x⟩,⟨n,Γ,truth,single y⟩]
    else none
  | .unique => some [⟨n,Γ,truth,single a⟩,⟨n,Γ,truth,single b⟩,⟨n,Γ,b,a⟩]
  | .empty x => some [⟨n,Γ,truth,single x⟩,⟨n,Γ,x,.bot⟩]
  | .replace t x y =>
    if t.valid (n+1) ∧ a = t.inst x ∧ b = t.inst y then some [⟨n,Γ,x,y⟩,⟨n,Γ,y,x⟩] else none

theorem sound (r : Order) (g : Goal) (h : Solved (r.step g)) :
    g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Γ at e
  change eval ρ a ⊑ eval ρ b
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
  case hyp i =>
    split at h <;> try contradiction
    exact e (a,b) (List.mem_of_getElem? ‹Γ[i]? = some (a,b)›)
  case trans c =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact Ty.trans (p _ e) (q _ e)
  case cut x y =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact q _ (e.cons (p _ e))
  case split x y =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    by_cases c : eval ρ x ⊑ eval ρ y
    · exact p _ (e.cons c)
    · rw [Ty.sub_iff_empty] at c
      have m : ∃ v, eval ρ (diff x y) v :=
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
  case exclude =>
    split at h <;> try contradiction
    exact fun v n => False.elim (n ((solved_one ..).mp h _ e v (fun z => z)))
  case disjoint =>
    split at h <;> try contradiction
    exact fun v n m => (solved_one ..).mp h _ e v m n
  case arr =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact arrow_mono (p _ e) (q _ e)
  case prod =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact product_mono (p _ e) (q _ e)
  case prodApart =>
    split at h <;> try contradiction
    intro v m k
    cases v <;> try contradiction
    split at h
    · exact (solved_one ..).mp h ρ e _ m.1 k.1
    · exact (solved_one ..).mp h ρ e _ m.2 k.2
  case pairL =>
    split at h <;> try contradiction
    have d := (solved_one ..).mp h ρ e
    simpa only [eval,product_one,runtime] using d
  case pairR =>
    split at h <;> try contradiction
    have d := (solved_one ..).mp h ρ e
    simpa only [eval,product_one,runtime] using d
  case apart =>
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rintro _ rfl eq; exact (by assumption : _ ≠ _) (runtime_inj eq)
    · rename_i x _ _
      cases x <;> try contradiction
      all_goals rintro _ rfl; exact id
  case literal v =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact (Hierarchy.one_le ..).mpr ((holds_single ..).mpr ⟨runtime v,rfl⟩)
  case paired x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨u,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨v,r⟩ := (holds_single ..).mp (Goal.fact q e)
    exact (Hierarchy.one_le ..).mpr ((holds_single ..).mpr ⟨.pair u v,by rw [eval,l,r,product_one]⟩)
  case unique =>
    obtain ⟨p,q,d⟩ := (solved_three ..).mp h
    obtain ⟨x,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨y,r⟩ := (holds_single ..).mp (Goal.fact q e)
    have k : eval ρ b ⊑ eval ρ a := d _ e
    rw [l,r,Hierarchy.one_le] at k
    rw [l,r,show y = x from k]
    exact Ty.refl _
  case empty =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨_,_,u⟩ := Goal.witness p q e
    exact False.elim u
  case replace t x y =>
    split at h <;> try contradiction
    obtain ⟨_,rfl,rfl⟩ := ‹t.valid (n+1) ∧ a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rw [eval_inst,eval_inst,Ty.ext (p _ e) (q _ e)]
    exact Ty.refl _

end Order
end ProofSTT.Foundation.Omega.Check
