import ProofSTT.Foundation.PointSyntax
import ProofSTT.Foundation.Arithmetic

/-! Arithmetic consequences of truth at a single point. -/
namespace ProofSTT.Foundation.Boundary.Point
open Ty T

/-- Every inclusion problem has an equivalent plain inclusion problem.
Only the answers at idFn are preserved, not the sets at either endpoint. -/
theorem valid (a b : T) : Upper.Valid (.lit idFn) (claim a b) ↔ Upper.Valid a b :=
  forall_congr' (fun ρ => claim_iff ρ a b)

theorem arithmetic (p : Algebra.Arithmetic.Formula) :
    plain (claim truth (Upper.formula p)) ∧ (claim truth (Upper.formula p)).scopedAt 0 ∧
    (Algebra.Upper.TrueInNat p ↔ Upper.Valid (.lit idFn) (claim truth (Upper.formula p))) :=
  ⟨plain_claim ..,scoped_claim rfl (Upper.fragment p).2.1,(Upper.lower p).trans (valid ..).symm⟩

end ProofSTT.Foundation.Boundary.Point
