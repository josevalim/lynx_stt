import ProofSTT.Foundation.Universe.W.Binding

/-! Natural numbers represented by unary trees of runtime pairs. -/
namespace ProofSTT.Foundation.Universe

open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)

universe u

def numbers := mu (.join truth (.prod truth (.var 0)))

noncomputable def num (i : Nat) := runtime.{u} (T.encode i)
def numerals : Subset.{u} := fun x => ∃ i, x = num i

@[simp] theorem num_eq {i j} : num.{u} i = num j ↔ i = j :=
  ⟨fun e => numeral_inj (runtime_inj e),congrArg num⟩

theorem num_zero : num.{u} 0 = runtime .nil := rfl
theorem num_succ (n) : num.{u} (n+1) = node (runtime .nil) (num n) := rfl

theorem num_in (i) : numerals.{u} (num i) := ⟨i,rfl⟩
theorem numerals_sub : numerals.{u} ⊑ spread any := by
  rintro _ ⟨i,rfl⟩; exact ⟨_,trivial,rfl⟩

theorem num_small : IsSmall.{u} numerals := (IsSmall.runtimeSet _).sub numerals_sub

theorem Closed.num {U : Subset.{u}} (c : Closed U) : InU U numerals :=
  c.down c.base numerals_sub

theorem numbers_valid : numbers.valid 0 := by decide +kernel

theorem eval_numbers (ρ : Env.{u}) : eval ρ numbers = numerals := by
  apply Ty.ext
  · apply mu_least
    rintro z (e|⟨_,_,rfl,rfl,⟨i,rfl⟩⟩)
    · exact ⟨0,e⟩
    · exact ⟨i+1,rfl⟩
  · rintro _ ⟨i,rfl⟩
    apply (eval_mu ..).mpr
    intro X c
    induction i with
    | zero => exact c _ (.inl rfl)
    | succ i ih => exact c _ (.inr (at_node.mpr ⟨rfl,ih⟩))

end ProofSTT.Foundation.Universe
