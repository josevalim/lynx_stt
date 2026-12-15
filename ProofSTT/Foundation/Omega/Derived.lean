import ProofSTT.Foundation.Omega.Goals

/-! Audited shortcuts on expanded expressions. General recursion uses
two separate premises, for monotonicity and the induction step. -/
namespace ProofSTT.Foundation.Omega.Check
open Term Ty

inductive Derived where
  | internal (x y : Term)
  | external
  | assume (x y body : Term)
  | contradiction (x : Term)
  | positive (body : Term)
  | fixed (body : Term)
  | induct (body : Term)
  | box
  | unbox
  deriving Repr

def homogeneous := Term.iUnion numbers (rankAt (.var 0))

theorem homogeneous_iff (ρ v) : eval ρ homogeneous v ↔ ∃ i, carrier i v := by
  rw [homogeneous,eval_union]
  constructor
  · rintro ⟨x,h,m⟩
    obtain ⟨i,rfl⟩ := (eval_numbers ..).mp h
    rw [rank_eq (i := i) rfl] at m; exact ⟨_,m⟩
  · rintro ⟨i,m⟩
    exact ⟨_,(eval_numbers ..).mpr ⟨i,rfl⟩,by rw [rank_eq (i := i) rfl]; exact m⟩

/-- Componentwise boxing forgets all mixed pairs. Unboxing an
inclusion requires evidence that every input belongs to a finite rank. -/
theorem boxes_iff (A B) : boxes A ⊑ boxes B ↔ ∀ i, slice i A = slice i B := by
  constructor
  · exact fun h i => (box_eq ..).mp (h _ ⟨i,rfl⟩)
  · rintro h _ ⟨i,rfl⟩; exact (box_eq ..).mpr (h i)

namespace Derived

def step (r : Derived) (g : Goal) : Option (List Goal) :=
  let ⟨n,Γ,a,b⟩ := g
  match r with
  | .internal x y =>
    if a = truth ∧ b = inc x y then some [⟨n,Γ,x,y⟩] else none
  | .external => some [⟨n,Γ,truth,inc a b⟩]
  | .assume x y p =>
    if a = truth ∧ b = imp (inc x y) p then some [⟨n,(x,y)::Γ,truth,p⟩] else none
  | .contradiction x => some [⟨n,Γ,truth,x⟩,⟨n,Γ,truth,notP x⟩]
  | .positive t =>
    if a = truth ∧ b = increasing t ∧ t.positive then some [] else none
  | .fixed t =>
    if a = truth ∧ b = eqv t.mu (t.inst t.mu) then some [⟨n,Γ,truth,increasing t⟩] else none
  | .induct t =>
    if a = t.mu then some [⟨n,Γ,truth,increasing t⟩,⟨n,Γ,t.inst (.meet a b),b⟩] else none
  | .box => match a,b with
    | .box x,.box y => some [⟨n,Γ,x,y⟩,⟨n,Γ,y,x⟩]
    | _,_ => none
  | .unbox => some [⟨n,Γ,a,homogeneous⟩,⟨n,Γ,.box a,.box b⟩]

theorem sound (r : Derived) (g : Goal) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Γ at e
  change eval ρ a ⊑ eval ρ b
  cases r <;> simp only [step] at h
  case internal x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact prove ((holds_inc ..).mpr ((solved_one ..).mp h _ e))
  case external =>
    exact (holds_inc ..).mp (Goal.fact ((solved_one ..).mp h) e)
  case assume x y p =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact prove ((holds_imp ..).mpr fun c =>
      Goal.fact ((solved_one ..).mp h) (e.cons ((holds_inc ..).mp c)))
  case contradiction x =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact False.elim ((holds_not ..).mp (Goal.fact q e) (Goal.fact p e))
  case positive t =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,p⟩ := ‹a = _ ∧ b = _ ∧ t.positive›
    exact prove ((increasing_iff ..).mpr (mono ρ p))
  case fixed t =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    have m : MonotoneAt ρ t := (increasing_iff ..).mp (Goal.fact ((solved_one ..).mp h) e)
    exact prove ((holds_eqv ..).mpr (fixed_of_mono ρ m).symm)
  case induct t =>
    split at h <;> try contradiction
    subst a
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    have k : eval ρ (t.inst (.meet t.mu b)) ⊑ eval ρ b := q _ e
    rw [eval_inst,eval_meet] at k
    exact Term.induction ρ ((increasing_iff ..).mp (Goal.fact p e)) k
  case box =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rw [eval_box,eval_box,Ty.ext (p _ e) (q _ e)]
    exact Ty.refl _
  case unbox =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    intro x m
    obtain ⟨i,y,rfl⟩ := (homogeneous_iff ..).mp (p ρ e x m)
    have k := (boxes_iff ..).mp (q ρ e) i
    exact (congrFun k y).mp m

end Derived
end ProofSTT.Foundation.Omega.Check
