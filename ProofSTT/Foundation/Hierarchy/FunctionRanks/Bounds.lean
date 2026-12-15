import ProofSTT.Foundation.Hierarchy.FunctionRanks.Space
import ProofSTT.Foundation.Hierarchy.Rank.Scope

/-!
The tighter rank bound applies to the syntax too. None of the internal
binders needs to quantify one level above the output code. This matters
when counting the order of the resulting arithmetic interpretation.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Rank.Safe
variable {Γ : Scope} {n i j : Nat} {a b : Term}

theorem under (h : Safe n (i::Γ) j a) (k : Nat) : Safe n (i::k::Γ) j a.under :=
  ⟨valid_under_at h.valid k, by rw [Term.under,bounded_rename]; exact h.bounded⟩

theorem single (d : i ≤ n+1) (h : Safe n Γ i a) : Safe n Γ 0 (Term.single i a) :=
  union d h (inc d h.up here)

theorem typed (d : i ≤ n+1) (h : Safe n Γ i a) (t : Safe n Γ i b) :
    Safe n Γ 0 (Term.typed i a b) := meet (single d h) (inc d h t)

theorem squash (d : i ≤ n+1) (h : Safe n Γ i a) : Safe n Γ 0 (Term.squash i a) :=
  union d h yes

theorem ex (d : i ≤ n+1) (h : Safe n (i::Γ) j a) : Safe n Γ j (Term.ex i a) :=
  neg (all d h.neg)

theorem decode (d : i+1 ≤ n+1) (h : Safe n Γ (i+1) a) :
    Safe n Γ i (decodeSet i a) :=
  ex (Nat.le_of_succ_le d) (select (inc d here.box h.up) here)

theorem back (p : Promotion i j) (d : j ≤ n+1) (h : Safe n Γ j a) :
    Safe n Γ i (p.back a) := by
  induction p generalizing a with
  | id => exact h
  | step q ih => exact ih (Nat.le_of_succ_le d) (decode d h)

theorem fiber (d : i ≤ n+1) (h : Safe n Γ i a) (t : Safe n Γ i b) :
    Safe n Γ i (Term.fiber i a b) :=
  collect d (inc d (prod t.up here) h.up)

theorem mu (d : i ≤ n+1) (h : Safe n (i::Γ) i b) : Safe n Γ i (Term.mu i b) :=
  all d (join (neg (select (inc d h here) any)) here)

theorem token (i : Nat) (s : Bool) : Safe n Γ i (Universes.token i s) := by
  induction i with
  | zero => cases s <;> exact lit _
  | succ i ih => exact ih.box

end Rank.Safe

namespace FunctionRanks
open Rank (Safe)
variable (k : Nat) {Γ : Scope} {a b f x : Term}

theorem safe_head (s : Safe k Γ (k+1) x) : Safe k Γ (k+1) (head k x) :=
  .collect (Nat.le_refl _) (.squash (Nat.le_refl _) (.meet s.up (.prod .here .any)))

theorem safe_tail (s : Safe k Γ (k+1) x) : Safe k Γ k (tail k x) :=
  .decode (Nat.le_refl _) (.collect (Nat.le_refl _)
    (.squash (Nat.le_refl _) (.meet s.up (.prod .any .here))))

theorem safe_table (Γ : Scope) : Safe k Γ (k+1) (table k) :=
  let d := Nat.le_refl (k+1)
  .mu d (.join
    (.ex (Nat.le_succ k) (.prod (.box .here) (.box (.prod (.token ..) .here))))
    (.union d .here (.union d .next
      (.prod (.prod (safe_head k .next) (safe_head k .here))
        (.box (.join (.token ..) (.join (.prod (.token ..) (safe_tail k .next))
          (.prod (.token ..) (safe_tail k .here)))))))))

theorem safe_flatten (s : Safe k Γ (k+1) x) : Safe k Γ k (flatten k x) :=
  .decode (Nat.le_refl _) (.fiber (Nat.le_refl _) (safe_table ..) s)

theorem safe_expand (s : Safe k Γ k x) : Safe k Γ (k+1) (expand k x) :=
  .collect (Nat.le_refl _) (.inc (Nat.le_refl _) (.prod .here s.up.box) (safe_table ..))

variable {i j k : Nat} (u : Promotion i k) (v : Promotion j (k+1))

theorem safe_lam (s : Safe k Γ i a) (t : Safe k (i::Γ) j b) :
    Safe k Γ (k+1) (lam u v a b) :=
  .box (.union (Nat.le_succ_of_le u.le) s (.prod (.send u (Nat.le_succ k) .here)
    (safe_flatten k (.send v (Nat.le_refl _) t))))

theorem safe_app (h : Safe k Γ (k+1) f) (s : Safe k Γ i x) :
    Safe k Γ j (app u v f x) :=
  .back v (Nat.le_refl _) (safe_expand k (.fiber (Nat.le_succ k)
    (.decode (Nat.le_refl _) h) (.send u (Nat.le_succ k) s)))

theorem safe_pi (s : Safe k Γ i a) (t : Safe k (i::Γ) j b) :
    Safe k Γ (k+1) (pi u v a b) :=
  let result := safe_app u v (Γ := i::(k+1)::Γ) .next .here
  .collect (Nat.le_refl _) (.meet (.eqv (Nat.le_refl _) .here (safe_lam u v s.up result))
    (.every (Nat.le_succ_of_le u.le) s.up (.typed v.le result (t.under _))))

end FunctionRanks
end ProofSTT.Foundation.Hierarchy
