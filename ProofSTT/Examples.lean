import ProofSTT.Checker
import ProofSTT.Programs
import ProofSTT.GraphCheck

namespace ProofSTT.Portable
open Programs

def mapClaim : Code :=
  .arr (.arr (.param 0) (.param 1)) (.arr (.list (.param 0)) (.list (.param 1)))

def mapProof : Deriv :=
  let L := Code.list (.param 1)
  .lam (.recList (.sub .nil .nil (.fold (.inl .refl)))
    (.sub (.cell (.param 1) L) (.cons (.app (.param 0) .var .var) .var)
      (.fold (.inr .refl))))

theorem mapChecked : mapProof.check [] Programs.map mapClaim = true := by decide

theorem portableMap (M : Model) : (Cmd.eval [] Programs.map).Has (mapClaim.den M) :=
  Deriv.sound mapChecked M

/-- Occurrence typing in the two branches. -/
def classify : Expr := .lam (.ifNil (.var 0) (.var 0) (.var 0))
def classifyClaim : Code := .arr .top (.join .nil (.neg .nil))
def classifyProof : Deriv := .lam (.ifHeadNil
  (.sub (.meet .top .nil) .var (.inl (.right .refl)))
  (.sub (.meet .top (.neg .nil)) .var (.inr (.right .refl))))

theorem classifyChecked : classifyProof.check [] classify classifyClaim = true := by decide

/-- Prove list covariance using an explicit invariant, without a list variance primitive. -/
def listSub (p : Sub) : Sub :=
  .induct (.casesOf (.fold (.inl .refl))
    (.fold (.inr (.cell p (.right .refl)))))

theorem listChecked : (listSub .top).check (.list (.param 0)) (.list .top) = true :=
  by decide

/-- Constant function. The inner binder must leave the outer singleton intact. -/
def first : Expr := .lam (.lam (.var 1))
def firstClaim : Code := .pi .top (.pi .top (.param 1))
def firstProof : Deriv := .depLam (.depLam
  (.sub (.meet (.param 1) .top) .var (.left .refl)))

theorem firstChecked : firstProof.check [] first firstClaim = true := by decide

def applied : Expr := .app (.app first (.atom "kept")) .nil
def appliedProof : Deriv :=
  .inst .top (.atom "kept") .nil
    (.inst .top (.pi .top (.param 1)) (.atom "kept") firstProof .atom .top)
    .nil .top

theorem appliedChecked : appliedProof.check [] applied (.atom "kept") = true := by decide

theorem appliedRuns : (Cmd.eval [] applied).Runs (.atom "kept") := by
  obtain ⟨v,r,h⟩ := Deriv.sound appliedChecked (fun _ => Ty.any)
  exact (show v = .atom "kept" from h) ▸ r
end ProofSTT.Portable

namespace ProofSTT.Graph.Examples
open BExpr Ty
/-- An infinite carrier, partitioned by a single test. -/
def tests : Fin 3 → Test Nat
  | 0 => ⟨fun n => decide (n = 0),fun n => decide (n = 0)⟩
  | 1 => ⟨fun n => decide (n ≠ 0),fun n => decide (n ≠ 0)⟩
  | _ => ⟨fun _ => true,fun _ => true⟩

theorem covered : Covers tests (edgesOf [0,1]) := by
  apply covers_of_partition
  intro x
  cases x with
  | zero => exact ⟨0,by simp,fun _ => ⟨rfl,rfl⟩⟩
  | succ x =>
    refine ⟨1,by simp,fun i => ?_⟩
    unfold tests
    split <;> simp

def overloaded : BExpr (Fin 3) := .and (.atom 0) (.atom 1)

theorem graph_sub : overloaded.denote (fun i => (tests i).ty) ⊑ (tests 2).ty :=
  (Graph.check_iff tests covered overloaded (.atom 2)).mp (by decide)

theorem graph_strict : ¬ (tests 2).ty ⊑ overloaded.denote (fun i => (tests i).ty) :=
  fun h => (by decide : Graph.check tests (edgesOf [0,1]) (.atom 2) overloaded ≠ true)
    ((Graph.check_iff tests covered (.atom 2) overloaded).mpr h)
end ProofSTT.Graph.Examples
