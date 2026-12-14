import ProofSTT.Families
import ProofSTT.Programs

/-! Relate the executable function type to mathematical dependent sections.
A closure can realize at most one section on a given domain. -/
namespace ProofSTT
open Ty Cmd
namespace Realization

def space (A : VTy) : Space := ⟨Val,A⟩
def family (A : VTy) (B : Val → VTy) (x : (space A).El) := space (B x.val)
abbrev Section (A : VTy) (B : Val → VTy) := (Space.pi (space A) (family A B)).El

variable {A C : VTy} {B : Val → VTy} {f : Val}

def Realizes (f : Val) (s : Section A B) : Prop :=
  ∀ x : (space A).El, (call f x.val).Runs (Space.app s x).val

theorem unique {s t : Section A B} (hs : Realizes f s) (ht : Realizes f t) : s = t := by
  apply Subtype.ext
  funext x
  exact deterministic (hs x) (ht x)

noncomputable def extract (h : dep A B f) : Section A B :=
  Space.lam fun x =>
    let r := h.2 x.val x.property
    ⟨Classical.choose r,(Classical.choose_spec r).2⟩

theorem realizes_extract (h : dep A B f) : Realizes f (extract h) :=
  fun x => (Classical.choose_spec (h.2 x.val x.property)).1

theorem dep_iff : dep A B f ↔ callable f ∧ ∃ s : Section A B, Realizes f s := by
  refine ⟨fun h => ⟨h.1,extract h,realizes_extract h⟩,?_⟩
  rintro ⟨c,s,r⟩
  exact ⟨c,fun x a => ⟨_,r ⟨x,a⟩,(Space.app s ⟨x,a⟩).property⟩⟩

/-- Subsumption and extraction commute on a smaller domain. -/
theorem restrict (h : dep A B f) (sub : C ⊑ A) :
    extract (dep_sub (E := B) sub (fun _ _ => Ty.refl _) f h) =
      Space.restrict sub (extract h) :=
  unique (realizes_extract _) (fun x => realizes_extract h (Space.cast sub x))

/-- The higher-order computation map(id) realizes the mathematical identity,
including the proof that its result is still in the recursive input type. -/
theorem mapId (A : VTy) :
    ∃ f, (eval [] (.app Programs.map Programs.identity)).Runs f ∧
      Realizes (A := lists A) (B := fun _ => lists A) f (Space.lam fun x => x) := by
  obtain ⟨f,r,h⟩ := Programs.mapId A
  exact ⟨f,r,fun x => h x.val x.property⟩

/-- Some mathematical functions cannot be realized by any closure. -/
theorem not_surjective :
    ∃ s : Section Ty.any (fun _ => Ty.any), ∀ f, ¬ Realizes f s := by
  classical
  let flip := fun x : Val =>
    if (call x x).Runs .nil then Val.atom "other" else Val.nil
  refine ⟨Space.lam (fun x => ⟨flip x.val,trivial⟩),?_⟩
  intro f h
  have r : (call f f).Runs (flip f) := h ⟨f,trivial⟩
  unfold flip at r
  split at r
  · rename_i k
    cases deterministic k r
  · rename_i k
    exact k r
end Realization
end ProofSTT
