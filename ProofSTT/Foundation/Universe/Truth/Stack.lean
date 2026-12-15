import ProofSTT.Foundation.Universe.Pure.Validity

/-!
Between two distinct hereditary universes every subset of the
smaller domain has a code in the larger one. Hence a finite stack
can hold arbitrary type-variable assignments at the smaller level.
-/
namespace ProofSTT.Foundation.Universe.Truth
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Limit (start parts parts_pair parts_start parse parse_code get fetch tagged)
open Hierarchy.Truth (unary binary)
universe u

variable {U V A B R : Subset.{u}} {x y z s : Obj.{u}}
variable {ρ : Env.{u}} {a b d e p r t : Term}

structure Step (U V : Subset.{u}) : Prop where
  src : Hereditary U
  dst : Hereditary V
  strict : InU V U

noncomputable section

def lookup (s : Obj.{u}) : Env.{u}
  | 0 => contents (parts s).1
  | i+1 => lookup (parts s).2 i

theorem lookup_start : lookup.{u} start = emptyEnv := by
  funext i; induction i with
  | zero => rw [lookup,parts_start]; exact contents_atom .nil trivial
  | succ i ih => rw [lookup,parts_start]; exact ih

theorem lookup_step (k : boxes A x) : lookup (node x s) = push A (lookup s) := by
  funext i; cases i with
  | zero => rw [lookup,parts_pair,push]; exact contents_eq k
  | succ i => rw [lookup,parts_pair]; rfl

variable (h : Step U V)

theorem Step.sub (h : Step U V) : domain U ⊑ domain V :=
  Strata.mono (contains h.src h.dst h.strict)

theorem Step.names (h : Step U V) (q : A ⊑ domain U) : InU V A :=
  Strata.subsets h.src h.dst h.strict q

theorem Step.space (h : Step U V) : InU V (domain U) := h.names (Ty.refl _)

/-- The name is independent of which inclusion proof was used. -/
def entry (h : Step U V) (q : A ⊑ domain U) := (h.names q).small.code
def cons (h : Step U V) (q : A ⊑ domain U) (s) := node (entry h q) s

inductive Stack (h : Step U V) : Obj.{u} → Prop
  | start : Stack h Limit.start
  | more {s : Obj.{u}} {A : Subset.{u}} (q : A ⊑ domain U) : Stack h s → Stack h (cons h q s)

include h

theorem boxed_entry (q : A ⊑ domain U) : boxes A (entry h q) := (h.names q).small.witness
theorem entry_in (q : A ⊑ domain U) : domain V (entry h q) :=
  code h.dst.toClosed (h.names q).code
theorem lookup_cons (q : A ⊑ domain U) (s) : lookup (cons h q s) = push A (lookup s) :=
  lookup_step (boxed_entry h q)
theorem cons_in (q : A ⊑ domain U) (t : domain V s) : domain V (cons h q s) :=
  paired h.dst.toClosed (entry_in h q) t

theorem power_iff : power (domain U) x ↔ ∃ A, ∃ q : A ⊑ domain U, x = entry h q :=
  ⟨by rintro ⟨A,q,k⟩; exact ⟨A,q,box_unique k (boxed_entry h q)⟩,
    by rintro ⟨A,q,rfl⟩; exact ⟨A,q,boxed_entry h q⟩⟩

theorem stack_in (m : Stack h s) : domain V s := by
  induction m with
  | start => exact all_runtime h.dst.toClosed _
  | more q _ ih => exact cons_in h q ih

end
end ProofSTT.Foundation.Universe.Truth
