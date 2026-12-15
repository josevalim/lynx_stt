import ProofSTT.Foundation.Hierarchy.Higher.Upper.Symbols

/-! Value binders range only over codes. Predicate binders may range over
all functions, since only their restriction to codes is ever inspected. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Ty

abbrev Names (Γ : List Kind) := Nat → (i : Nat) → Family Γ i
def Assigns {Γ} (s : Names Γ) (ν : Values Γ) (ρ : Assignment) :=
  ∀ n i, restrict ((s n i).value ν) = ρ n i

variable {Γ : List Kind} {s : Names Γ} {ν : Values Γ} {ρ : Assignment} {i j : Nat}

def each (i : Nat) (p : Form (shape i::Γ) .prop) : Form Γ .prop :=
  .every (shape i) (.implies (.app (good i) (.var .here)) p)
def someAt (i : Nat) (p : Form (shape i::Γ) .prop) : Form Γ .prop :=
  .existsAt (shape i) (.conj (.app (good i) (.var .here)) p)

theorem each_iff (ν : Values Γ) (p : Form (shape i::Γ) .prop) :
    (each i p).value ν ↔ ∀ x : Domain i, p.value (extendEnv ν (encode i x)) := by
  simp only [each,Form.value,good_value]
  refine ⟨fun h x => h _ ⟨x,rfl⟩,?_⟩
  rintro h y ⟨x,e⟩
  exact (iff_of_eq (congrArg (fun z : Code i => p.value (extendEnv ν z)) e)).mpr (h x)

theorem someAt_iff (ν : Values Γ) (p : Form (shape i::Γ) .prop) :
    (someAt i p).value ν ↔ ∃ x : Domain i, p.value (extendEnv ν (encode i x)) := by
  simp only [someAt,Form.exists_iff,Form.conj_iff,Form.value,good_value]
  exact ⟨by rintro ⟨_,⟨x,rfl⟩,k⟩; exact ⟨x,k⟩,by rintro ⟨x,h⟩; exact ⟨_,⟨x,rfl⟩,h⟩⟩

namespace Names
def up (s : Names Γ) {a} : Names (a::Γ) := fun n i => (s n i).up

def none {Γ} : Names Γ := fun _ i => .lam (shape i) .absurd

def put (s : Names Γ) (i : Nat) (t : Family Γ i) : Names Γ :=
  push (fun j => if e : i = j then e ▸ t else .lam (shape j) .absurd) s

def withType (s : Names Γ) (i : Nat) : Names (predKind i::Γ) :=
  put s.up i (.var .here)
def withPoint (s : Names Γ) (i : Nat) : Names (shape i::Γ) :=
  put s.up i (.lam _ (.equal (.var .here) (.var (.next .here))))

end Names

namespace Assigns
theorem empty (ν : Values Γ) : Assigns Names.none ν zero := fun _ _ => rfl

theorem up (h : Assigns s ν ρ) {a} (x : Kind.meaning a) :
    Assigns s.up (extendEnv ν x) ρ := by
  intro n j
  rw [Names.up,Form.value_up,h n j]

theorem put (h : Assigns s ν ρ) (t : Family Γ i) :
    Assigns (s.put i t) ν (add (restrict (t.value ν)) ρ) := by
  rintro (_|n) j
  · by_cases e : i = j
    · subst j
      simp [Names.put,push]
    · simp [Names.put,push,add,slot,e]
      rfl
  · exact h n j

theorem withType (h : Assigns s ν ρ) (P : Code i → Prop) :
    Assigns (s.withType i) (extendEnv ν P) (add (restrict P) ρ) :=
  (h.up (a := predKind i) P).put (i := i) (.var .here)

theorem withPoint (h : Assigns s ν ρ) (x : Domain i) :
    Assigns (s.withPoint i) (extendEnv ν (encode i x)) (add (one x) ρ) := by
  have t := (h.up (a := shape i) (encode i x)).put (i := i)
    (.lam _ (.equal (.var .here) (.var (.next .here))))
  have e : restrict (i := i) (fun v => v = encode i x) = one x := by
    funext y
    exact propext ⟨encode_inj i,congrArg (encode i)⟩
  rw [← e]
  exact t

end Assigns

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
