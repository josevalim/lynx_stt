import ProofSTT.Algebra.Dependent.Derive

/-!
The identity type contains exactly nil when the two interpretations
agree. Its eliminator accepts a motive depending on both the right
endpoint and the equality witness. A dependent pair can be eliminated
by a function returning the motive specialized at the constructed pair.
-/
namespace ProofSTT.Algebra.Dependent
open T

/-- Position zero names the equality witness, position one the endpoint. -/
def atEq (motive x proof : T) := motive.bind (push proof (push x T.var))

theorem atEq_endpoint (motive x proof : T) :
    atEq motive x proof = (motive.inst proof.up).inst x := by
  rw [atEq,inst,inst,bind_comp]
  apply congrArg (fun s => motive.bind s)
  funext i
  cases i with
  | zero => exact (inst_up proof x).symm
  | succ => rfl

theorem atEq_proof (motive x proof : T) :
    atEq motive x proof = (motive.bind (liftSub (push x T.var))).inst proof := by
  rw [atEq,inst,bind_comp]
  apply congrArg (fun s => motive.bind s)
  funext i
  cases i with
  | zero => rfl
  | succ j => exact (inst_up (push x T.var j) proof).symm

/-- In a two-argument function, the most recent variable is the payload. -/
def packed (motive : T) := motive.bind
  (push (tuple (.var 1) (.var 0)) (fun i => T.var (i+2)))

theorem unpack_motive (motive x y : T) :
    ((packed motive).bind (liftSub (push x T.var))).inst y = motive.inst (tuple x y) := by
  rw [packed,inst,inst,bind_comp,bind_comp]
  apply congrArg (fun s => motive.bind s)
  funext i
  cases i with
  | zero =>
    change tuple (x.up.inst y) y = tuple x y
    rw [inst_up]
  | succ => rfl

theorem inst_pi (a b x : T) :
    (pi a b).inst x = pi (a.inst x) (b.bind (liftSub (push x T.var))) := by
  rw [pi,inst,bind_every]
  rfl

namespace Derive

variable {Γ : Context} {v f p a b x y : T}

def proofEq (e : Has Γ p (ident x y)) : D Γ top (eqv p .nil) :=
  singleton_eq (cast e (D.refl T.nil).left) D.single_nil

def J (motive : T) (e : Has Γ p (ident x y)) (d : Has Γ v (atEq motive x .nil)) :
    Has Γ v (atEq motive y p) := by
  have move : D Γ (atEq motive x .nil) (atEq motive y .nil) := by
    rw [atEq_endpoint,atEq_endpoint]
    exact (D.congruence _ (readEq e)).forward
  have proof : D Γ (atEq motive y .nil) (atEq motive y p) := by
    rw [atEq_proof,atEq_proof]
    exact (D.congruence _ (proofEq e)).backward
  exact cast d (move.trans proof)

def eliminate (motive : T) (d : Has Γ p (sum a b))
    (h : Has Γ f (pi a (pi b (packed motive)))) :
    Has Γ (call (call f (fst p)) (snd p)) (motive.inst p) := by
  let facts := T.meet (typed p (sum a b)) (typed f (pi a (pi b (packed motive))))
  let k : D ((top,facts)::Γ) top facts := D.hyp 0
  refine D.cut (d.both h) ?_
  let i := invoke k.projectR (first k.projectL)
  rw [inst_pi] at i
  let j := invoke i (second k.projectL)
  rw [unpack_motive] at j
  exact cast j (D.congruence motive (eta k.projectL)).backward

def concrete (l : Has Γ x a) (r : Has Γ y b) :
    Has Γ (tuple x y) (sum x y.up) :=
  packPair (exactType l) (by rw [inst_up]; exact exactType r)

def first_beta (l : Has Γ x a) (r : Has Γ y b) :
    D Γ top (eqv (fst (tuple x y)) x) :=
  singleton_eq (first (concrete l r)) l.projectL

def second_beta (l : Has Γ x a) (r : Has Γ y b) :
    D Γ top (eqv (snd (tuple x y)) y) := by
  let k := second (concrete l r)
  rw [inst_up] at k
  exact singleton_eq k r.projectL

end Derive

theorem ident_iff (ρ : Model) (x y : T) (v : Val) :
    (ident x y).den ρ v ↔ v = .nil ∧ x.den ρ = y.den ρ :=
  and_congr Iff.rfl (den_eqv ..)

end ProofSTT.Algebra.Dependent
