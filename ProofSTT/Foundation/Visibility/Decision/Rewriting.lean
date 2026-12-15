import ProofSTT.Foundation.Visibility.Decision.Selector
import ProofSTT.Algebra.Rewriting.Compiler
import ProofSTT.Foundation.Legacy

/-! The impossibility holds also for programs that may inspect the
syntax *as trees*, even when the closure machine cannot. -/
namespace ProofSTT.Foundation.Boundary.Visibility.Decision
open Ty Execution T
open Hierarchy.Truth (code parse unary binary index)

variable {a b t : T} {A B M : VTy} {ρ σ : Model} {v x y z f e : Val} {n k : Nat}
variable {mode side : Bool}
open Algebra.Rewriting (System outputs)

def Rewrites (F : VTy → Prop) (s : System) :=
  ∀ a : T, Permitted F a → (∃ o, outputs s (code a) o) ∧
    ∀ o, outputs s (code a) o → ∃ t, o = code t ∧ plain t ∧ t.den blank = (totality a).den blank

theorem Rewrites.selected {F s} (h : Rewrites F s) : Selected F := by
  let r := Legacy.embed (Algebra.Rewriting.graph s)
  have e (x y) : r.den blank (.cons x y) ↔ outputs s x y := by
    unfold r
    rw [Legacy.den_embed]
    exact Algebra.Rewriting.graph_iff ..
  refine ⟨r,Legacy.embed_scoped (Algebra.Rewriting.graph_closed _),fun a p m => ?_⟩
  have t := h a p
  refine ⟨t.1.imp (fun _ k => (e ..).mpr k),fun o k => ?_⟩
  obtain ⟨b,w,u,z⟩ := t.2 _ ((e ..).mp k)
  exact ⟨b,w,u,by rw [z]⟩

theorem no_rewriter (s : System) : ¬Rewrites twoChoices s :=
  fun h => no_selector h.selected

end ProofSTT.Foundation.Boundary.Visibility.Decision
