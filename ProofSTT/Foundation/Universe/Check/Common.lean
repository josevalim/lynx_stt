import ProofSTT.Foundation.Universe.Check.Goals

/-! The shared structural, Boolean, function and binder instructions.
The unboxing rule requires an actual small left operand. -/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

theorem order_sound (r : Order) (g : Goal) (h : Solved.{u} (r.step g)) :
    Valid.{u} g := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Γ at e
  change eval ρ a ⊑ eval ρ b
  cases r <;> simp only [Order.step] at h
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
    rintro _ ⟨x,y,rfl,p,q⟩ k
    have m := And.intro p q
    replace k := at_node.mp k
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
      all_goals rintro _ rfl ⟨_,_,p,_⟩; exact atom_node p
  case literal v =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact (one_le ..).mpr ((holds_single ..).mpr ⟨runtime v,rfl⟩)
  case paired x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨u,l⟩ := (holds_single ..).mp (Valid.fact p e)
    obtain ⟨v,r⟩ := (holds_single ..).mp (Valid.fact q e)
    exact (one_le ..).mpr ((holds_single ..).mpr ⟨node u v,by rw [eval,l,r,product_one]⟩)
  case unique =>
    obtain ⟨p,q,d⟩ := (solved_three ..).mp h
    obtain ⟨x,l⟩ := (holds_single ..).mp (Valid.fact p e)
    obtain ⟨y,r⟩ := (holds_single ..).mp (Valid.fact q e)
    have k : eval ρ b ⊑ eval ρ a := d _ e
    rw [l,r,one_le] at k
    rw [l,r,show y = x from k]
    exact Ty.refl _
  case empty =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    obtain ⟨_,_,u⟩ := Valid.witness p q e
    exact False.elim u
  case replace t x y =>
    split at h <;> try contradiction
    obtain ⟨_,rfl,rfl⟩ := ‹t.valid (n+1) ∧ a = _ ∧ b = _›
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rw [eval_inst,eval_inst,Ty.ext (p _ e) (q _ e)]
    exact Ty.refl _

theorem binder_sound (r : Binder) (g : Goal) (h : Solved.{u} (r.step g)) :
    Valid.{u} g := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Γ at e
  change eval ρ a ⊑ eval ρ b
  cases r <;> simp only [Binder.step] at h
  case value =>
    intro v m
    rw [← eval_up ρ (one v) b]
    exact (solved_one ..).mp h _ (e.extend m) v rfl
  case unpack =>
    split at h <;> try contradiction
    rename_i x y
    rintro _ ⟨u,w,rfl,p,q⟩
    have k := And.intro p q
    have right : eval (push (one u) ρ) y.up w := by rw [eval_up]; exact k.2
    have ctx := (e.extend (a := x) (v := u) k.1).extend right
    rw [← eval_up ρ (one u) b,← eval_up _ (one w) b.up]
    exact (solved_one ..).mp h _ ctx (node u w) (at_node.mpr ⟨rfl,rfl⟩)
  case unionL =>
    split at h <;> try contradiction
    rintro v ⟨x,m,k⟩
    rw [← eval_up ρ (one x) b]
    exact (solved_one ..).mp h _ (e.extend m) v k
  case unionR x =>
    split at h <;> try contradiction
    obtain ⟨s,u,k⟩ := (solved_three ..).mp h
    obtain ⟨v,l,m⟩ := Valid.witness s u e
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
    obtain ⟨v,l,m⟩ := Valid.witness s u e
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

def derivedStep (r : Derived) (g : Goal) : Option (List Goal) :=
  match r with
  | .unbox => some [fact g.depth g.ctx (small g.lhs),
      ⟨g.depth,g.ctx,.box g.lhs,.box g.rhs⟩]
  | _ => r.step g

theorem derived_sound (r : Derived) (g : Goal) (h : Solved.{u} (derivedStep r g)) : Valid.{u} g := by
  obtain ⟨n,Γ,a,b⟩ := g
  intro ρ e
  change Satisfies ρ Γ at e
  change eval ρ a ⊑ eval ρ b
  cases r <;> simp only [derivedStep,Derived.step] at h
  case internal x y =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact prove ((holds_inc ..).mpr ((solved_one ..).mp h _ e))
  case external =>
    exact (holds_inc ..).mp (Valid.fact ((solved_one ..).mp h) e)
  case assume x y p =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    exact prove ((holds_imp ..).mpr fun c =>
      Valid.fact ((solved_one ..).mp h) (e.cons ((holds_inc ..).mp c)))
  case contradiction x =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    exact False.elim ((holds_not ..).mp (Valid.fact q e) (Valid.fact p e))
  case positive t =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl,p⟩ := ‹a = _ ∧ b = _ ∧ t.positive›
    exact prove ((increasing_iff ..).mpr (mono ρ p))
  case fixed t =>
    split at h <;> try contradiction
    obtain ⟨rfl,rfl⟩ := ‹a = _ ∧ b = _›
    have m : MonotoneAt ρ t := (increasing_iff ..).mp (Valid.fact ((solved_one ..).mp h) e)
    exact prove ((holds_eqv ..).mpr (fixed_of_mono ρ m).symm)
  case induct t =>
    split at h <;> try contradiction
    subst a
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    have k : eval ρ (t.inst (.meet t.mu b)) ⊑ eval ρ b := q _ e
    rw [eval_inst,eval_meet] at k
    exact Universe.induction ρ ((increasing_iff ..).mp (Valid.fact p e)) k
  case box =>
    split at h <;> try contradiction
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    rw [eval_box,eval_box,Ty.ext (p _ e) (q _ e)]
    exact Ty.refl _
  case unbox =>
    obtain ⟨p,q⟩ := (solved_two ..).mp h
    have t := (holds_small ..).mp (Valid.fact p e)
    have k := (box_equal (B := eval ρ b) t).mp (q ρ e)
    rw [k]; exact Ty.refl _

end ProofSTT.Foundation.Universe.Check
