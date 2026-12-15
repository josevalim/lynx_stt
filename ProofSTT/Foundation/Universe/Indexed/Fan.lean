import ProofSTT.Foundation.Universe.Indexed.Vectors

/-! A parameterized family. A tip carries a value of the parameter,
a fork has two children and a fan has one child at each natural number.
The proof is uniform over all small parameters. -/
namespace ProofSTT.Foundation.Universe.Indexed.Fan
open Omega (Term)
open Omega.Term (truth every)
open Universe.Examples
open Vectors (form unitIntro)

def right := Term.lit (.atom "r")
def positions := Term.join truth right

def decl : Decl := ⟨truth,[
  ⟨"tip",readSet x,truth,.bot,truth⟩,
  ⟨"fork",truth,truth,positions,truth⟩,
  ⟨"fan",truth,truth,numbers,truth⟩]⟩

def branch (fields positions : Script) :=
  both fields (universal (both unitIntro (both positions (universal unitIntro))))

def unit := form (.literal .nil)
def param := Rule.naming (.read names x) :: (outer ++ typedHyp 0 x names)
def two := form (.join truth right) ++ unit ++ form (.literal (.atom "r"))

def signatureProof := both outer (both unit (both (branch param (form .empty))
  (both (branch unit two) (both (branch unit (form .naturals)) refl))))

def formation := theoremOf (every names (named names decl.all))
  (universal (.indexed decl names .form :: signatureProof))

theorem open_scope : decl.valid 1 := by decide +kernel
theorem not_closed : decl.valid 0 = false := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem accepted : formation.check := by decide +kernel

universe u

theorem arbitrary (ρ : Env.{u}) {A : Subset.{u}} (s : IsSmall A) :
    IsSmall (eval (push (Ty.one s.code) ρ) decl.all) := by
  have t : holds ρ (every names (named names decl.all)) :=
    Certificate.sound accepted ρ ground (runtime .nil) rfl
  have m : eval ρ names s.code := by rw [eval_names]; exact ⟨_,s.witness⟩
  exact ((holds_named ..).mp ((holds_every ..).mp t _ m)).small

end ProofSTT.Foundation.Universe.Indexed.Fan
