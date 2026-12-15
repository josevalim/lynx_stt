import ProofSTT.Foundation.Hierarchy.Tarski.Identity
import ProofSTT.Foundation.Hierarchy.Examples

/-!
Polymorphic identity, a type-valued function, dependent packages
and an open identity eliminator. These definitions work at every finite
level. Sample instantiations are available as portable certificates.
-/
namespace ProofSTT.Foundation.Hierarchy.Tarski
open Term

namespace Demo
variable (i : Nat)

def types := Telescope.snoc .nil (i+1) (.univ i)
def el := E.el i (.var 0)
def points := (types i).snoc i (el i)

theorem well : (types i).Ok := Telescope.ok.snoc (valid_universe _ _)
theorem formed : (types i).Form i (el i) := valid_decode (valid_here ..)
theorem pointOk : (points i).Ok := (well i).snoc (formed i)

def setVar : Has (types i) (i+1) (.var 0) (.univ i) :=
  .var (well i) (.here (a := .univ i))

def setVar' : Has (points i) (i+1) (.var 1) (.univ i) :=
  .var (pointOk i) (.there (.here (a := .univ i)))

def point : Has (points i) i (.var 0) (el i).up := .var (pointOk i) .here

def idFamily := E.pi i i (el i) (el i).up
def idTerm := E.lam i i (el i) (.var 0)
def inner := max i i + 1
def outer := max (i+1) (inner i) + 1

/-- λ A : Uᵢ. λ x : El A. x -/
def polyId : Has .nil (outer i)
    (.lam (i+1) (inner i) (.univ i) (idTerm i)) (.pi (i+1) (inner i) (.univ i) (idFamily i)) :=
  .lam (.lam (point i))

/-- λ A : Uᵢ. code (Π x : El A. El A) -/
def endomorphisms : Has .nil (max (i+1) (inner i + 1) + 1)
    (.classify (i+1) (inner i) (.univ i) (idFamily i))
    (.pi (i+1) (inner i + 1) (.univ i) (.univ (inner i))) :=
  Has.classify Telescope.ok (valid_universe _ _) (Has.lam (point i)).valid.2.2

def idAt {a : E} (s : Telescope.nil.Form i a) : Has .nil (inner i)
    (.app (i+1) (inner i) (.lam (i+1) (inner i) (.univ i) (idTerm i)) (.code a))
    ((idFamily i).inst (.code a)) :=
  .app (Has.lam (point i)).valid.2.2 (polyId i) (.code Telescope.ok s)

/-- Specialize the type-valued function and transport along El(code A) = A. -/
def specialization {a : E} (s : Telescope.nil.Form i a) : Proves .nil (.eq (inner i)
    (.display (i+1) (inner i) (.classify (i+1) (inner i) (.univ i) (idFamily i)) (.code a))
    (.pi i i a a.up)) := by
  let c : Has .nil (i+1) (.code a) (.univ i) := .code Telescope.ok s
  let u := Has.classifyBeta (Has.lam (point i)).valid.2.2 c
  have k : Family .nil i (inner i) (.pi i i (.var 0) (.var 1)) :=
    Mixed.valid_pi _ _ (valid_here ..) (valid_up (valid_here ..) _)
  let v := Has.cong k (Has.decode Telescope.ok s)
  exact .trans u v

def recovered : Proves (types i) (.eq (i+1) (.code (el i)) (.var 0)) :=
  .rebox (setVar i)

def packed : Has (points i) (max (i+1) i) (.pack i (el i).up (.var 0)) (.packages i) :=
  (point i).pack

def lifted (n : Nat) : Proves (points i) (.eq i (.lower i n (.raise i n (.var 0))) (.var 0)) :=
  (point i).downUp n

def powers : Proves (types i) (.eq i (.el i (.power i (el i))) (el i)) :=
  Has.unionPower (well i) (formed i)

/-- Specializing a whole telescope uses both assumptions, even though
the replacement for the type parameter is no longer a variable. -/
def assignment : Env .nil (points 0) (push .unit (push (.code .unit) E.var)) :=
  .snoc (.snoc (.nil Telescope.ok) (.code Telescope.ok (a := .unit) rfl))
    (.conv (.lit Telescope.ok .nil) (.symm (.decode Telescope.ok (a := .unit) rfl)))

def specializedPoint := (point 0).substitute assignment
def specializedType := (setVar' 0).substitute assignment

/-- For arbitrary values x, y and p : x = y, use the motive
(y,p) ↦ {y} × {p}. The diagonal value (x,[]) now inhabits {y} × {p}. -/
def values := Telescope.snoc (.snoc .nil 0 (.neg .bot)) 0 (.neg .bot)
def equalityCtx := values.snoc 0 (.eq 0 (.var 1) (.var 0))

def identityElim : Has equalityCtx 0 (.prod (.var 2) .unit) (.prod (.var 1) (.var 0)) := by
  let w : equalityCtx.Ok := rfl
  let p : Has equalityCtx 0 (.var 0) (.eq 0 (.var 2) (.var 1)) :=
    .var w (.here (a := .eq 0 (.var 1) (.var 0)))
  let x : Has equalityCtx 0 (.var 2) (.neg .bot) :=
    .var w (.there (.there (.here (a := .neg .bot))))
  let v : Has equalityCtx 0 .unit .unit := .lit w .nil
  let pairProof : Has equalityCtx 0 (.prod (.var 2) .unit) (.prod (.var 2) .unit) :=
    .name (Derivation.paired x.compile.projectL v.compile.projectL)
  exact Has.J (b := .prod (.var 1) (.var 0)) rfl p pairProof

end Demo

def demo (name : String) {Γ i t a} (d : Has Γ i t a) : Examples.Checked :=
  ⟨name,d.certificate,d.accepted⟩

open Demo in
def examples : List Examples.Checked := [
  demo "universeIdentity" (polyId 1),
  demo "codeFamily" (endomorphisms 0),
  demo "typeBeta" (specialization 0 (a := .unit) rfl),
  demo "universeEta" (recovered 1),
  demo "dependentPack" (packed 0),
  demo "liftRoundTrip" (lifted 0 2),
  demo "unionPower" (powers 1),
  demo "parallelSubst" specializedType,
  demo "identityElim" identityElim]

end ProofSTT.Foundation.Hierarchy.Tarski
