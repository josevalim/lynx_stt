import ProofSTT.Foundation.Universe.Sorts.Proof.Maps

/-! The sort index selects both the product and its evidence. The
impredicative branch can quantify even over the entire carrier. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}

namespace Sequent
open Sorts (sort hasSort productAt lambdaAt applyAt imax)

def everyBound (h : Scoped n Γ) (u : a.valid n) (v : b.valid (n+1)) :
    Sequent n Γ (every a b) truth :=
  left (refl h rfl) (by simp [inter,valid,u,v])

def impredicative (h : Scoped n Γ) (u : a.valid n) (v : b.valid (n+1)) :
    Fact n Γ (hasSort (every a b) 0) := (everyBound h u v).proposition

def form (d : Fact n Γ (hasSort a i)) (p : Fact (n+1) (Omega.Check.extend Γ a) (hasSort b j)) :
    Fact n Γ (hasSort (productAt j a b) (imax i j)) := by
  cases j with
  | zero => exact impredicative d.ctx d.body p.body
  | succ j =>
    let l := imax i (j+1) - 1
    have e : imax i (j+1) = l + 1 := by unfold l; simp only [imax]; omega
    let u := d.raise (j := l+1) (by unfold l; simp only [imax]; omega)
    let v := p.raise (j := l+1) (by unfold l; simp only [imax]; omega)
    rw [e]
    exact namedPi (closed d.ctx l) u (by rw [sort_up]; exact v)

def allProofs (s : Sequent (n+1) (Omega.Check.extend Γ a) b truth)
    (u : Fact (n+1) (Omega.Check.extend Γ a) (typed t b)) :
    Fact n Γ (typed truth (every a b)) :=
  fromProof (universal (truthOf s u))

def abstraction (d : j ≠ 0 → Fact n Γ (small a))
    (p : Fact (n+1) (Omega.Check.extend Γ a) (hasSort b j))
    (u : Fact (n+1) (Omega.Check.extend Γ a) (typed t b)) :
    Fact n Γ (typed (lambdaAt j a t) (productAt j a b)) := by
  cases j with
  | zero => exact allProofs p.ofProp u
  | succ j => exact piIntro (d (by omega)) u

def application (u : Fact n Γ (typed f (productAt j a b))) (v : Fact n Γ (typed x a)) :
    Fact n Γ (typed (applyAt j f x) (b.inst x)) := by
  cases j with
  | succ j => exact piElim u v
  | zero =>
    have s := u.sub.dst
    simp only [productAt,Scope.valid_every,Bool.and_eq_true] at s
    exact fromProof (specialize (truthOf (everyBound u.ctx s.1 s.2) u) v)

def beta (d : j ≠ 0 → Fact n Γ (small a))
    (p : Fact (n+1) (Omega.Check.extend Γ a) (hasSort b j))
    (u : Fact (n+1) (Omega.Check.extend Γ a) (typed t b)) (v : Fact n Γ (typed x a)) :
    Fact n Γ (eqv (applyAt j (lambdaAt j a t) x) (t.inst x)) := by
  cases j with
  | succ j => exact piBeta (smallGraph (d (by omega)) p.smallOf u) v
  | zero => exact specialize (universal (proofEq p.ofProp u).symm) v

def eta (u : Fact n Γ (typed f (productAt j a b))) :
    Fact n Γ (eqv (lambdaAt j a (applyAt j f.up (.var 0))) f) := by
  cases j with
  | succ j => exact piEta u
  | zero =>
    have s := u.sub.dst
    simp only [productAt,Scope.valid_every,Bool.and_eq_true] at s
    exact (proofEq (everyBound u.ctx s.1 s.2) u).symm

def extensional (u : Fact n Γ (typed f (productAt j a b)))
    (v : Fact n Γ (typed g (productAt j a b)))
    (e : Fact (n+1) (Omega.Check.extend Γ a)
      (eqv (applyAt j f.up (.var 0)) (applyAt j g.up (.var 0)))) : Fact n Γ (eqv f g) := by
  cases j with
  | succ j => exact piExt u v e
  | zero =>
    have s := u.sub.dst
    simp only [productAt,Scope.valid_every,Bool.and_eq_true] at s
    exact irrelevant (everyBound u.ctx s.1 s.2) u v

end Sequent
end ProofSTT.Foundation.Universe
