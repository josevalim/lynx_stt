import ProofSTT.Foundation.Legacy

/-! Syntactic compatibility. Translating an old open derivation does not
require renumbering its context or weakening a positivity check. -/
namespace ProofSTT.Foundation

namespace Legacy

theorem variance (t : Old) (i : Nat) (p : Bool) :
    (embed t).variance i p = t.variance i p := by
  unfold embed
  induction t generalizing i p <;>
    simp [translate,Algebra.T.variance,T.variance,contract,T.iInter,T.total,T.diff,
      T.variance_up,T.nil,T.atom,T.lam, *]

theorem rename_contract (a b : T) (r : Nat → Nat) :
    (contract a b).rename r = contract (a.rename r) (b.rename r) := by
  have e : b.up.rename (T.liftRen r) = (b.rename r).up := by
    rw [T.up,T.rename_comp,T.rename_comp]; rfl
  simp only [contract,T.iInter,T.total,T.diff,T.rename,e]
  rfl

theorem bind_contract (a b : T) (s : Nat → T) :
    (contract a b).bind s = contract (a.bind s) (b.bind s) := by
  simp only [contract,T.iInter,T.total,T.diff,T.bind,T.bind_up]
  rfl

theorem rename (t : Old) (r : Nat → Nat) :
    embed (t.rename r) = (embed t).rename r := by
  have lifts (r : Nat → Nat) : Algebra.T.liftRen r = T.liftRen r := by
    funext k; cases k <;> rfl
  unfold embed
  induction t generalizing r <;>
    simp [translate,Algebra.T.rename,T.rename,rename_contract,T.nil,T.atom,T.lam, *]

theorem bind (t : Old) (s : Nat → Old) :
    embed (t.bind s) = (embed t).bind (fun i => embed (s i)) := by
  have lifts (s : Nat → Old) :
      (fun i => embed (Algebra.T.liftSub s i)) = T.liftSub (fun i => embed (s i)) := by
    funext k
    cases k with
    | zero => rfl
    | succ k => exact rename (s k) Nat.succ
  unfold embed at *
  induction t generalizing s <;>
    simp [translate,Algebra.T.bind,T.bind,bind_contract,T.nil,T.atom,T.lam, *]

theorem inst (t x : Old) : embed (t.inst x) = (embed t).inst (embed x) := by
  rw [Algebra.T.inst,T.inst,bind]
  congr 1
  funext k; cases k <;> rfl

end Legacy
end ProofSTT.Foundation
