import ProofSTT.Mathematics

/-! Derivations connecting set-theoretic programs to mathematical reasoning. -/
namespace ProofSTT.Math
open Ty Portable Cmd

def uniform (f : Val) := ∀ A : VTy, (A ⇛ A) f

/-- Derive the equality of semantic types by supplying the two inclusion
certificates as premises of predicate extensionality. -/
def uniformIdentity : D.{0} [] (uniform = dep Ty.any one) :=
  antisymm
    (.inclusion (a := endo) (b := exactId) toExact (fun _ => Ty.any) (by decide))
    (.inclusion (a := exactId) (b := endo) fromExact (fun _ => Ty.any) (by decide))

/-- The bad output need not be a literal. Determinism is the only
machine-specific proof rule used in this derivation. -/
def excludeWrong : D.{0} [] (∀ x y : Val, x ≠ y → uniform ⊑ ∼ₜ (one x ⇛ one y)) := by
  refine .gen fun x => .gen fun y => .intro (.gen fun f => .intro (.intro ?_))
  let C := call f x
  let result := fun a v => C.Runs v ∧ v = a
  let Γ := [(one x ⇛ one y) f,uniform f,x ≠ y]
  have first : D.{0} Γ (∃ v, result x v) :=
    .mp (.inst (.right (.inst (P := fun A => (A ⇛ A) f) .second (one x))) x) (.refl x)
  refine .unpack first fun v => ?_
  have other : D.{0} (result x v :: Γ) (∃ w, result y w) :=
    .mp (.inst (.right .second) x) (.refl x)
  refine .unpack other fun w => ?_
  have eq : D.{0} (result y w :: result x v :: Γ) (v = w) :=
    .unique (c := C) (.left .second) (.left .here)
  exact .mp (.hyp (p := x ≠ y) (by simp))
    (.trans (.symm (.right .second)) (.trans eq (.right .here)))

/-- A portable derivation, followed by a mathematical postcondition proof
using the concrete pair's components. -/
def twiceResult : D.{0} [] ((eval [] (.app twice Programs.identity)).Runs
    (.cons .nil (.atom "ok"))) := by
  let c := eval [] (.app twice Programs.identity)
  let A := Code.cell .nil (.atom "ok")
  let M : Model := fun _ => Ty.any
  have p : D.{0} [] (c.Has (A.den M)) :=
    .program (.app endo twiceProof polyId) M appliedTwice
  refine .unpack (P := fun v => c.Runs v ∧ A.den M v) p (fun v => ?_)
  cases v <;> try exact .absurd (.right .here)
  rename_i h t
  exact .subst (fun y => c.Runs (.cons .nil y)) (.right (.right .here))
    (.subst (fun x => c.Runs (.cons x t)) (.left (.right .here)) (.left .here))
end ProofSTT.Math
