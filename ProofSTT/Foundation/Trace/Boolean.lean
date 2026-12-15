import ProofSTT.Foundation.Trace.Numbers
import ProofSTT.Foundation.Trace.Profile

/-! Equivalent to matching joint profiles is the agreement of all
Boolean inclusions between arrow tests, relative to the function sort. -/
namespace ProofSTT.Foundation.Trace
open Ty Execution
open T (encode)

variable {f g x y z p : Val} {r : Result} {i o : Option Val} {A B C : VTy}
variable {S : Family} {xs : Inputs} {G : Graph Val} {n : Nat}

abbrev Formula := BExpr (VTy × VTy)
def graph (t : VTy × VTy) := Graph.arrow t.1 t.2
def runtime (t : VTy × VTy) := ordinary t.1 t.2

def StaticSub (a b : Formula) := a.denote graph ⊑ b.denote graph
def ClosureSub (a b : Formula) := (callable ⋒ a.denote runtime) ⊑ b.denote runtime

def Agree (S : Family) :=
  ∀ a b, Over S (atoms a ++ atoms b) → (StaticSub a b ↔ ClosureSub a b)

theorem transfer {a b : Formula} (h : StaticSub a b) : ClosureSub a b := by
  intro f k
  obtain ⟨G,_,_,m⟩ := finite k.1 (atoms a ++ atoms b)
  have z : a.denote runtime f ↔ a.denote graph G := agree_at a fun ⟨A,B⟩ t =>
    m A B (List.mem_append_left _ t)
  have w : b.denote runtime f ↔ b.denote graph G := agree_at b fun ⟨A,B⟩ t =>
    m A B (List.mem_append_right _ t)
  exact w.mpr (h G (z.mp k.2))

theorem Reverse.agree (k : Reverse S) : Agree S := by
  intro a b over
  refine ⟨transfer,fun h G u => ?_⟩
  obtain ⟨f,c,m⟩ := k _ over G
  have z : a.denote runtime f ↔ a.denote graph G := agree_at a fun ⟨A,B⟩ t =>
    m A B (List.mem_append_left _ t)
  have w : b.denote runtime f ↔ b.denote graph G := agree_at b fun ⟨A,B⟩ t =>
    m A B (List.mem_append_right _ t)
  exact w.mp (h f ⟨c,z.mpr u⟩)

theorem Agree.reverse (k : Agree S) : Reverse S := by
  intro ts over G
  apply Classical.byContradiction
  intro no
  let p := fun t => graph t G
  have s : ClosureSub (describe p ts) (.not .top) := by
    intro f h
    exact fun _ => no ⟨f,h.1,fun A B => (describe_iff ..).mp h.2 (A,B)⟩
  have p := (k (describe p ts) (.not .top) (by simpa [atoms_describe,atoms])).mpr s
  exact p G ((describe_iff ..).mpr (fun _ _ => Iff.rfl)) trivial

theorem exact (S : Family) : Agree S ↔ Routable S :=
  ⟨fun h => h.reverse.routable,fun h => h.reverse.agree⟩

theorem numeric (s : active S ⊑ numerals) : Agree S ↔ Unbounded S :=
  ⟨fun h => (numbers_iff s).mp h.reverse,fun h => ((numbers_iff s).mpr h).agree⟩

end ProofSTT.Foundation.Trace
