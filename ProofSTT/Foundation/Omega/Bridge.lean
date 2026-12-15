import ProofSTT.Foundation.Omega.Bound
import ProofSTT.Foundation.Omega.Interpreter
import ProofSTT.Foundation.Omega.Goals
import ProofSTT.Foundation.Hierarchy.Sharing.Encode

/-!
Two certificate bridges. Both replay the entire lower-rank script.
One imports its translated endpoints. The other proves membership in
the single universal truth set at the limit. The interpretation theorem
alone grants no acceptance path.
-/
namespace ProofSTT.Foundation.Omega.Check
open Term Ty
open Hierarchy (Packed)
open Hierarchy.Rank (parse code)

def quoted (a : Term) (t : Hierarchy.Term) : Bool :=
  match a with
  | .lit v => let u := parse v; decide (u = t) && decide (code u = v)
  | _ => false

theorem quoted_iff (a : Term) (t : Hierarchy.Term) : quoted a t ↔ a = .lit (code t) := by
  cases a <;> simp [quoted]
  constructor
  · rintro ⟨rfl,k⟩; exact k.symm
  · rintro rfl; simp

def translated (a b : Term) (c : Hierarchy.Certificate) :=
  fits c.level c.lhs a && fits c.level c.rhs b &&
    decide (a = atRank c.level c.lhs) && decide (b = atRank c.level c.rhs)

theorem translated_iff (a b : Term) (c : Hierarchy.Certificate) :
    translated a b c ↔ a = atRank c.level c.lhs ∧ b = atRank c.level c.rhs := by
  simp only [translated,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨⟨⟨fits_at ..,fits_at ..⟩,rfl⟩,rfl⟩⟩

def statement (c : Hierarchy.Certificate) := Hierarchy.Term.inc c.level c.lhs c.rhs
def reflected (a b : Term) (c : Hierarchy.Certificate) :=
  quoted a (statement c) && decide (b = reflects)

inductive Bridge where
  | direct (proof : Packed)
  | quote (proof : Packed)

namespace Bridge

def accept (r : Bridge) (a b : Term) :=
  match r with
  | .direct p => p.expand.any fun c => translated a b c && c.check
  | .quote p => p.expand.any fun c => reflected a b c && c.check

def step (r : Bridge) (g : Goal) : Option (List Goal) :=
  if r.accept g.lhs g.rhs then some [] else none

theorem sound (r : Bridge) (g : Goal) (h : Solved (r.step g)) : g.Valid := by
  obtain ⟨n,Γ,a,b⟩ := g
  simp only [step] at h
  split at h <;> try contradiction
  rename_i k
  intro ρ _
  change eval ρ a ⊑ eval ρ b
  cases r with
  | direct p =>
    cases q : p.expand <;> simp [accept,q,translated_iff] at k
    obtain ⟨⟨rfl,rfl⟩,u⟩ := k
    exact (inclusion ..).mpr (Hierarchy.Certificate.sound u) ρ
  | quote p =>
    cases q : p.expand <;> simp [accept,q,reflected,quoted_iff] at k
    obtain ⟨⟨rfl,rfl⟩,u⟩ := k
    obtain ⟨s,t⟩ := Hierarchy.Certificate.sorted u
    rw [eval_lit,Hierarchy.one_le]
    exact (reflects_subtyping ρ s t).mpr (Hierarchy.Certificate.sound u)

end Bridge
end ProofSTT.Foundation.Omega.Check
