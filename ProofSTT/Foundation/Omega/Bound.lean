import ProofSTT.Foundation.Omega.Translate
import ProofSTT.Foundation.Hierarchy.Rank.Strict

/-!
Converting a binary rank field into unary syntax can be expensive.
An untrusted proof can request a translation only if the submitted
endpoint is large enough already. This guard never rejects a match.
-/
namespace ProofSTT.Foundation.Omega
open Term

def depth : Term → Nat
  | .neg a | .box a | .all a => depth a + 1
  | .iUnion a b | .arr a b | .join a b | .meet a b | .prod a b =>
    max (depth a) (depth b) + 1
  | _ => 1

@[simp] theorem depth_rename (a : Term) (r) : depth (a.rename r) = depth a := by
  induction a generalizing r <;> simp [depth,Term.rename, *]

@[simp] theorem depth_up (a : Term) : depth a.up = depth a := depth_rename ..

theorem depth_region (i) : i ≤ depth (region i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    simp only [region,next,peers,changed,collect,refineBy,select,squash,diff,depth,depth_up]
    omega

theorem depth_translate (a : Hierarchy.Term) : a.bounded (depth (translate a)) := by
  suffices ∀ m, depth (translate a) ≤ m → a.bounded m from this _ (Nat.le_refl _)
  induction a <;> intro m h <;> simp only [translate,depth] at h <;>
    simp only [Hierarchy.Term.bounded,Bool.and_eq_true,decide_eq_true_eq]
  case all j a k =>
    have u := depth_region j
    simp only [forSets,Term.guard,select,inc,notP,squash,diff,depth,depth_up] at h
    exact ⟨by omega,k m (by omega)⟩
  case iUnion j a b l r =>
    have u := depth_region j
    simp only [forValues,restrict,depth] at h
    exact ⟨⟨by omega,l m (by omega)⟩,r m (by omega)⟩
  all_goals first | rfl | (rename_i l r; exact ⟨l m (by omega),r m (by omega)⟩) |
    (rename_i k; exact k m (by omega))

def fits (i : Nat) (a : Hierarchy.Term) (t : Term) : Bool :=
  i ≤ depth t && a.bounded (depth t)

theorem fits_at (i a) : fits i a (atRank i a) := by
  simp only [fits,atRank,restrict,depth,Bool.and_eq_true,decide_eq_true_eq]
  have u := depth_region i
  exact ⟨by omega,Hierarchy.Rank.bounded_mono (by omega) a (depth_translate a)⟩

end ProofSTT.Foundation.Omega
