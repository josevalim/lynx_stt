import ProofSTT.Foundation.Tableau

/-!
Structural, Boolean and product rules for inclusions. The split rule
either adds a proved inclusion locally or introduces an actual member of
its difference as a fresh singleton. This is classical case analysis.
No rule decides the truth of an arbitrary inclusion.
-/
namespace ProofSTT.Foundation
open Ty

inductive Order where
  | refl
  | top
  | bot
  | hyp (index : Nat)
  | trans (mid : T)
  | cut (x y : T)
  | split (x y : T)
  | bool (fuel : Nat)
  | schema (lhs rhs : T) (args : List T)
  | left
  | right
  | both
  | inl
  | inr
  | casesOf
  | neg
  | exclude
  | disjoint
  | prod
  | prodApart (first : Bool)
  | pairL
  | pairR
  | apart
  | literal (v : Val)
  | paired (x y : T)
  | unique
  | empty (x : T)
  | replace (body x y : T)
  deriving Repr

namespace Order
open T

def assign (args : List T) (i : Nat) := args[i]?.getD .bot

def step (r : Order) (g : Goal) : Option (List Goal) :=
  let ⟨Γ,a,b⟩ := g
  match r with
  | .refl => if a = b then some [] else none
  | .top => if b = T.top then some [] else none
  | .bot => if a = T.bot then some [] else none
  | .hyp i => if Γ[i]? = some (a,b) then some [] else none
  | .trans c => some [⟨Γ,a,c⟩,⟨Γ,c,b⟩]
  | .cut x y => some [⟨Γ,x,y⟩,⟨(x,y)::Γ,a,b⟩]
  | .split x y => some [⟨(x,y)::Γ,a,b⟩,⟨extend Γ (.diff x y),a.up,b.up⟩]
  | .bool n => if Tableau.prove n Γ a b then some [] else none
  | .schema x y args =>
    if a = x.bind (assign args) ∧ b = y.bind (assign args) then some [⟨[],x,y⟩] else none
  | .left => match a with
    | .meet x _ => some [⟨Γ,x,b⟩]
    | _ => none
  | .right => match a with
    | .meet _ y => some [⟨Γ,y,b⟩]
    | _ => none
  | .both => match b with
    | .meet x y => some [⟨Γ,a,x⟩,⟨Γ,a,y⟩]
    | _ => none
  | .inl => match b with
    | .join x _ => some [⟨Γ,a,x⟩]
    | _ => none
  | .inr => match b with
    | .join _ y => some [⟨Γ,a,y⟩]
    | _ => none
  | .casesOf => match a with
    | .join x y => some [⟨Γ,x,b⟩,⟨Γ,y,b⟩]
    | _ => none
  | .neg => match a,b with
    | .neg x,.neg y => some [⟨Γ,y,x⟩]
    | _,_ => none
  | .exclude => match a with
    | .neg x => some [⟨Γ,T.top,x⟩]
    | _ => none
  | .disjoint => match b with
    | .neg y => some [⟨Γ,y,.neg a⟩]
    | _ => none
  | .prod => match a,b with
    | .prod x y,.prod u v => some [⟨Γ,x,u⟩,⟨Γ,y,v⟩]
    | _,_ => none
  | .prodApart first => match a,b with
    | .prod x y,.neg (.prod u v) =>
      if first then some [⟨Γ,x,.neg u⟩] else some [⟨Γ,y,.neg v⟩]
    | _,_ => none
  | .pairL => match a with
    | .lit (.cons x y) => some [⟨Γ,.prod (.lit x) (.lit y),b⟩]
    | _ => none
  | .pairR => match b with
    | .lit (.cons x y) => some [⟨Γ,a,.prod (.lit x) (.lit y)⟩]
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
      some [⟨Γ,truth,single x⟩,⟨Γ,truth,single y⟩]
    else none
  | .unique => some [⟨Γ,truth,single a⟩,⟨Γ,truth,single b⟩,⟨Γ,b,a⟩]
  | .empty x => some [⟨Γ,truth,single x⟩,⟨Γ,x,.bot⟩]
  | .replace t x y =>
    if a = t.inst x ∧ b = t.inst y then some [⟨Γ,x,y⟩,⟨Γ,y,x⟩] else none

theorem sound (op : Arrow) (r : Order) (g : Goal) (h : Solved op (r.step g)) :
    g.Valid op := by
  obtain ⟨Γ,a,b⟩ := g
  intro ρ e
  change Satisfies op ρ Γ at e
  change eval op ρ a ⊑ eval op ρ b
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
    by_cases c : eval op ρ x ⊑ eval op ρ y
    · exact p _ (e.cons c)
    · rw [Ty.sub_iff_empty] at c
      have m : ∃ v, eval op ρ (diff x y) v :=
        Classical.byContradiction fun n => c (fun v k => n ⟨v,k⟩)
      obtain ⟨v,u⟩ := m
      have k := q _ (e.extend u)
      simpa only [eval_up] using k
  case bool =>
    split at h <;> try contradiction
    exact Tableau.sound (by assumption) e
  case schema x y args =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    rw [eval_bind,eval_bind]
    exact (solved_one ..).mp h _ (by simp [Satisfies])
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
  case prod =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact pair_sub (p _ e) (q _ e)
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
    simpa only [eval,pair_one] using d
  case pairR =>
    split at h <;> try contradiction
    have d := (solved_one ..).mp h ρ e
    simpa only [eval,pair_one] using d
  case apart =>
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rintro _ rfl; assumption
    · rename_i x _ _
      cases x <;> try contradiction
      all_goals rintro _ rfl; exact id
  case literal v =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact (one_sub ..).mpr ((holds_single ..).mpr ⟨v,rfl⟩)
  case paired x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨u,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨v,r⟩ := (holds_single ..).mp (Goal.fact q e)
    exact (one_sub ..).mpr ((holds_single ..).mpr ⟨.cons u v,by rw [eval,l,r,pair_one]⟩)
  case unique =>
    obtain ⟨p,q,d⟩ := (solved_three ..).mp h
    obtain ⟨x,l⟩ := (holds_single ..).mp (Goal.fact p e)
    obtain ⟨y,r⟩ := (holds_single ..).mp (Goal.fact q e)
    have k : eval op ρ b ⊑ eval op ρ a := d _ e
    rw [l,r,one_sub] at k
    rw [l,r,show y = x from k]
    exact Ty.refl _
  case empty =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨_,_,u⟩ := Goal.witness p q e
    exact False.elim u
  case replace =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rw [eval_inst,eval_inst,Ty.ext (p _ e) (q _ e)]
    exact Ty.refl _

end Order
end ProofSTT.Foundation
