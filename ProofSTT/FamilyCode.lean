import ProofSTT.Checker

/-! Quantify over all value-indexed semantic families without adding a
universe of functions to the runtime carrier. Cons pairs encode a relation. -/
namespace ProofSTT.Portable
open Ty

def encodeFamily (F : Val → VTy) : VTy
  | .cons x y => F x y
  | _ => False

def decodeFamily (R : VTy) : Val → VTy := fun x y => R (.cons x y)

theorem familyRoundTrip (F : Val → VTy) : decodeFamily (encodeFamily F) = F := rfl

theorem allFamilies (P : (Val → VTy) → Prop) :
    (∀ R : VTy, P (decodeFamily R)) ↔ ∀ F, P F :=
  ⟨fun h F => h (encodeFamily F),fun h R => h (decodeFamily R)⟩

theorem existsFamily (P : (Val → VTy) → Prop) :
    (∃ R : VTy, P (decodeFamily R)) ↔ ∃ F, P F :=
  ⟨fun ⟨R,h⟩ => ⟨decodeFamily R,h⟩,fun ⟨F,h⟩ => ⟨encodeFamily F,h⟩⟩

theorem fiberAt {a : Code} {M : Model} {x : Val} (r : Code) (h : a.den M = one x) :
    (Code.fiber r a).den M = decodeFamily (r.den M) x := by
  funext y
  simp [Code.den,h,one,decodeFamily]

/-- ∀ F, Π x : Top, F(x) → {x} × F(x). Index 0 is x, index 1 is F. -/
def packClaim : Code :=
  let fx := Code.fiber (.param 1) (.param 0)
  .all (.pi .top (.arr fx (.cell (.param 0) fx)))

def pack : Expr := .lam (.lam (.cons (.var 1) (.var 0)))

def packProof : Deriv :=
  .poly (.depLam (.lam (.cons
    (.sub (.meet (.param 0) .top) .var (.left .refl)) .var)))

theorem packChecked : packProof.check [] pack packClaim = true := by decide

def packSpec (F : Val → VTy) :=
  dep Ty.any (fun x => F x ⇛ cell (one x) (fun _ => F x))

theorem packMeaning (M : Model) : packClaim.den M = fun f => ∀ F, packSpec F f := by
  funext f
  apply propext
  rw [← allFamilies (fun F => packSpec F f)]
  apply forall_congr'
  intro R
  have eq (x : Val) :
      (Code.fiber (.param 1) (.param 0)).den (extend (one x) (extend R M)) =
      decodeFamily R x :=
    fiberAt (a := .param 0) (x := x) (.param 1) rfl
  change dep Ty.any (fun x =>
    let fx := (Code.fiber (.param 1) (.param 0)).den (extend (one x) (extend R M))
    fx ⇛ cell (one x) (fun _ => fx)) f ↔ _
  simp only [eq, packSpec]

theorem packSound : (Cmd.eval [] pack).Has (fun f => ∀ F, packSpec F f) := by
  rw [← packMeaning (fun _ => Ty.any)]
  exact Deriv.sound packChecked _
end ProofSTT.Portable
