import ProofSTT.Foundation.Hierarchy.Tarski.Cumulative

/-! Syntactic substitution through the mixed products, sums,
projections and code operations used by the dependent source. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Mixed
variable {i j k : Nat} (u : Promotion i k) (v : Promotion j k)
  (σ : Nat → Term) (a b p : Term)

theorem bind_sum : (sum u v a b).bind σ = sum u v (a.bind σ) (b.bind (liftSub σ)) := by
  simp only [sum,Term.bind,u.bind_send,v.bind_send]; rfl

theorem bind_spec {r : Term} : (isSection u v r a b).bind σ =
    isSection u v (r.bind σ) (a.bind σ) (b.bind (liftSub σ)) := by
  simp only [isSection,Term.bind,bind_inc,bind_sum,every,inter,bind_single,bind_fiber,
    u.bind_send,bind_up]; rfl

theorem bind_pi : (pi u v a b).bind σ = pi u v (a.bind σ) (b.bind (liftSub σ)) := by
  simp only [pi,ex,Term.bind,bind_select,bind_spec,bind_up,bind_under]; rfl

theorem bind_pack : (pack u v a b).bind σ = pack u v (a.bind σ) (b.bind σ) := by
  rw [pack,pack,Term.bind,u.bind_send,v.bind_send]

theorem bind_first : (first u p).bind σ = first u (p.bind σ) := by
  simp only [first,bind_collect,squash,Term.bind,bind_up,u.bind_send,Term.top]; rfl

theorem bind_second : (second v p).bind σ = second v (p.bind σ) := by
  simp only [second,bind_collect,squash,Term.bind,bind_up,v.bind_send,Term.top]; rfl

end Mixed
end ProofSTT.Foundation.Hierarchy
