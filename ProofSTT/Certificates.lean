import ProofSTT.Typing

/-! First-order certificates. No Lean predicates or proof arguments appear in
the input. Parameters are universally interpreted by the soundness theorem. -/
namespace ProofSTT.Portable
open Ty

inductive Code where
  | param (i : Nat)
  | top
  | bot
  | atom (a : String)
  | nil
  | join (a b : Code)
  | meet (a b : Code)
  | neg (a : Code)
  | cell (a b : Code)
  | arr (a b : Code)
  | list (a : Code)
  | pi (domain body : Code)
  deriving Repr, DecidableEq

abbrev Model := Nat → VTy
def extend {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | n+1 => f n

def Code.den : Model → Code → VTy
  | M, .param i => M i
  | _, .top => Ty.any
  | _, .bot => Ty.empty
  | _, .atom a => one (.atom a)
  | _, .nil => one .nil
  | M, .join a b => den M a ⋓ den M b
  | M, .meet a b => den M a ⋒ den M b
  | M, .neg a => ∼ₜ (den M a)
  | M, .cell a b => ProofSTT.cell (den M a) (fun _ => den M b)
  | M, .arr a b => den M a ⇛ den M b
  | M, .list a => lists (den M a)
  | M, .pi a b => dep (den M a) (fun x => den (extend (one x) M) b)

inductive Sub where
  | refl | top | bot
  | trans (mid : Code) (l r : Sub)
  | left (p : Sub) | right (p : Sub) | both (l r : Sub)
  | inl (p : Sub) | inr (p : Sub) | casesOf (l r : Sub)
  | contra | excluded
  | neg (p : Sub)
  | cell (l r : Sub)
  | arr (dom cod : Sub)
  | pi (dom cod : Sub)
  | fold (p : Sub)
  | induct (step : Sub)
  deriving Repr

namespace Sub
/-- Check the stated conclusion, never a conclusion supplied by a subproof. -/
def check : Sub → Code → Code → Bool
  | .refl, a, b => decide (a = b)
  | .top, _, .top | .bot, .bot, _ => true
  | .trans c p q, a, b => check p a c && check q c b
  | .left p, .meet a _, b | .right p, .meet _ a, b => check p a b
  | .both p q, a, .meet b c => check p a b && check q a c
  | .inl p, a, .join b _ | .inr p, a, .join _ b => check p a b
  | .casesOf p q, .join a b, c => check p a c && check q b c
  | .contra, .meet a (.neg b), _ | .excluded, _, .join a (.neg b) => decide (a = b)
  | .neg p, .neg a, .neg b => check p b a
  | .cell p q, .cell a b, .cell c d => check p a c && check q b d
  | .arr p q, .arr a b, .arr c d | .pi p q, .pi a b, .pi c d => check p c a && check q b d
  | .fold p, a, .list b => check p a (.join .nil (.cell b (.list b)))
  | .induct p, .list a, b => check p (.join .nil (.cell a (.meet (.list a) b))) b
  | _, _, _ => false

theorem sound {M : Model} {d : Sub} {a b : Code} (ok : d.check a b = true) :
    a.den M ⊑ b.den M := by
  induction d generalizing a b M with
  | refl => simp [check] at ok; subst b; exact Ty.refl _
  | top => cases b <;> simp [check] at ok; exact fun _ _ => trivial
  | bot => cases a <;> simp [check] at ok; exact fun _ h => False.elim h
  | trans c _ _ i j =>
    simp [check] at ok
    exact Ty.trans (i ok.1) (j ok.2)
  | left _ i =>
    cases a <;> simp [check] at ok
    exact fun x h => i ok x h.1
  | right _ i =>
    cases a <;> simp [check] at ok
    exact fun x h => i ok x h.2
  | both _ _ i j =>
    cases b <;> simp [check] at ok
    exact fun x h => ⟨i ok.1 x h,j ok.2 x h⟩
  | inl _ i =>
    cases b <;> simp [check] at ok
    exact fun x h => .inl (i ok x h)
  | inr _ i =>
    cases b <;> simp [check] at ok
    exact fun x h => .inr (i ok x h)
  | casesOf _ _ i j =>
    cases a <;> simp [check] at ok
    exact fun x h => Or.elim h (i ok.1 x) (j ok.2 x)
  | contra =>
    cases a <;> try contradiction
    rename_i c d
    cases d <;> simp [check] at ok
    subst c
    exact fun _ h => False.elim (h.2 h.1)
  | excluded =>
    cases b <;> try contradiction
    rename_i c d
    cases d <;> simp [check] at ok
    subst c
    exact fun _ _ => Classical.em _
  | neg _ i =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact fun x h k => h (i ok x k)
  | cell _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    intro x h
    cases x <;> try contradiction
    exact ⟨i ok.1 _ h.1,j ok.2 _ h.2⟩
  | arr _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact dep_sub (i ok.1) (fun _ _ => j ok.2)
  | pi _ _ i j =>
    cases a <;> try contradiction
    cases b <;> simp [check] at ok
    exact dep_sub (i ok.1) (fun x _ => j (M := extend (one x) M) ok.2)
  | fold _ i =>
    cases b <;> simp [check] at ok
    exact Ty.trans (i ok) (listOp _).fold
  | induct _ i =>
    cases a <;> simp [check] at ok
    exact (listOp _).induction (P := b.den M) (i ok)

def toProof (M : Model) {d : Sub} {a b : Code} (ok : d.check a b = true) :
    Proof [] (.incl (a.den M) (b.den M)) :=
  .gen fun _ => .sub (sound (M := M) ok) .here
end Sub
end ProofSTT.Portable
