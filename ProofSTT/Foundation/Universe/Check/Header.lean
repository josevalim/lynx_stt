import ProofSTT.Foundation.Universe.Check.Claim

/-!
Expose the height used by a certificate. An empty list requires no
size assumption. A nonempty list must give exactly the successive
closed expressions for the canonical inner universes, starting at
zero. This also avoids expanding a tower from an untrusted integer.
-/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

theorem Supports.drop {i j : Nat} (h : Supports.{u} j) (p : i ≤ j) :
    Supports.{u} i := by
  cases i with
  | zero => exact ground
  | succ i =>
    cases j with
    | zero => contradiction
    | succ j =>
      exact supports_iff.mpr (small_stages (supports_iff.mp h) (Nat.le_of_succ_le_succ p))

namespace Check

def levelsFrom : Term → List Term → Bool
  | _, [] => true
  | t, s :: rest => decide (s = t) && levelsFrom (leastTy (.join s (.box s))) rest

def declarations (us : List Term) : Context := us.map fun a => (truth,small a)

def requirement : Nat → Term
  | 0 => truth
  | i+1 => small (inner i)

theorem required (ρ : Env.{u}) (n : Nat) :
    holds ρ (requirement n) ↔ Supports.{u} n := by
  cases n with
  | zero => exact ⟨fun _ => ground,fun _ => rfl⟩
  | succ i => exact small_inner ρ i

theorem declares (ρ : Env.{u}) {us : List Term} {i}
    (h : levelsFrom (inner i) us) (k : Supports.{u} (i + us.length)) :
    Satisfies ρ (declarations us) := by
  induction us generalizing i with
  | nil => simp [Satisfies,declarations]
  | cons s rest ih =>
    simp only [levelsFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,d⟩ := h
    apply Satisfies.cons
    · apply ih (i := i+1) d
      rw [List.length_cons] at k
      rwa [show i+1+rest.length = i+(rest.length+1) from by omega]
    · apply prove
      apply (small_inner ρ i).mpr
      exact k.drop (by simp)

theorem declares_zero (ρ : Env.{u}) {us : List Term}
    (h : levelsFrom (inner 0) us) (k : Supports.{u} us.length) :
    Satisfies ρ (declarations us) := declares ρ h (by simpa)

def levels (n : Nat) : List Term := (List.range' 0 n).map inner

theorem levels_ok (n : Nat) : levelsFrom (inner 0) (levels n) = true := by
  have t (n i : Nat) : levelsFrom (inner i) ((List.range' i n).map inner) = true := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ,List.map_cons,levelsFrom]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih (i+1)⟩
  exact t n 0

end Check
end ProofSTT.Foundation.Universe
