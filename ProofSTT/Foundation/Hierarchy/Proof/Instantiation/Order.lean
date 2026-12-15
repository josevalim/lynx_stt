import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Context

/-! Transform Boolean and structural instructions. A cut pushes one
assumption, the counterexample premise of a split pushes a variable
and two assumptions. Only the body of replacement binds a slot. -/
namespace ProofSTT.Foundation.Hierarchy.Instantiation
open Term

namespace Change
variable (m : Change)

def order : Order → Order
  | .hyp n => .hyp (m.idx n)
  | .trans c => .trans (c.bind m.σ)
  | .cut i a b => .cut i (a.bind m.σ) (b.bind m.σ)
  | .split i a b => .split i (a.bind m.σ) (b.bind m.σ)
  | .byCases a => .byCases (a.bind m.σ)
  | .empty i a => .empty i (a.bind m.σ)
  | .replace i t x y => .replace i (t.bind (liftSub m.σ)) (x.bind m.σ) (y.bind m.σ)
  | r => r

def orderKids : Order → List Change
  | .refl | .top | .bot | .hyp _ => []
  | .cut .. => [m,m.cons]
  | .split .. => [m.cons,m.extend]
  | .left | .right | .inl | .inr | .neg | .contra | .disjoint => [m]
  | .unique => [m,m,m]
  | _ => [m,m]

theorem order_ok (r : Order) :
    Preserves m r.step (m.order r).step (m.orderKids r) := by
  intro Γ Δ Θ Ξ i a b gs f h
  cases r <;> simp only [Order.step] at h
  case refl =>
    split at h <;> try contradiction
    rename_i e; subst b
    cases h
    exact ⟨[],by simp [order,Order.step],.nil⟩
  case top =>
    split at h <;> try contradiction
    rename_i e; subst b
    cases h
    exact ⟨[],by simp [order,Order.step,top,Term.bind],.nil⟩
  case bot =>
    split at h <;> try contradiction
    rename_i e; subst a
    cases h
    exact ⟨[],by simp [order,Order.step,Term.bind],.nil⟩
  case hyp n =>
    split at h <;> try contradiction
    rename_i e; cases h
    exact ⟨[],by simp [order,Order.step,f.facts n _ e,Claim.subst],.nil⟩
  case cut j x y =>
    cases h
    exact ⟨_,rfl,.cons f (.cons (f.cons j x y) .nil)⟩
  case split j x y =>
    cases h
    refine ⟨_,rfl,.cons (f.cons j x y) ?_⟩
    have e := @Stack.cons _ _ _ _ _ _ _ _ i a.up b.up (f.extend j (diff x y)) .nil
    simp only [Change.extend,Change.cons,Change.lift,bind_up] at e
    exact e
  case unique =>
    cases h
    have e := @Stack.cons _ _ _ _ _ _ _ _ 0 truth (single i a) f
      (@Stack.cons _ _ _ _ _ _ _ _ 0 truth (single i b) f
        (@Stack.cons _ _ _ _ _ _ _ _ i b a f .nil))
    simp only [bind_single] at e
    exact ⟨_,rfl,e⟩
  case empty j x =>
    cases h
    have e := @Stack.cons _ _ _ _ _ _ _ _ 0 truth (single j x) f
      (@Stack.cons _ _ _ _ _ _ _ _ j x .bot f .nil)
    simp only [bind_single] at e
    exact ⟨_,rfl,e⟩
  case replace j t x y =>
    split at h <;> try contradiction
    rename_i cond
    obtain ⟨s,rfl,rfl⟩ := cond
    cases h
    refine ⟨[⟨Θ,Ξ,j,x.bind m.σ,y.bind m.σ⟩,⟨Θ,Ξ,j,y.bind m.σ,x.bind m.σ⟩],
      ?_,.cons f (.cons f .nil)⟩
    simp [order,Order.step,bind_inst,f.family s]
  all_goals
    repeat' first | contradiction | split at h
    cases h
    first | exact ⟨_,rfl,.cons f .nil⟩ | exact ⟨_,rfl,.cons f (.cons f .nil)⟩

end Change
end ProofSTT.Foundation.Hierarchy.Instantiation
