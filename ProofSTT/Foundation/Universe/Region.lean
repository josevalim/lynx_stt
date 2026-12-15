import ProofSTT.Foundation.Universe.Types

/-!
Runtime data form a definable region. This requires neither a literal
for the whole type of machine values nor a test supplied by the host.
-/
namespace ProofSTT.Foundation.Universe

open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)

universe u

def leaves := Term.neg (.join (.prod top top) names)
def layer := Term.join leaves (.prod (.var 0) (.var 0))
def region := mu layer

theorem layer_valid : layer.valid 1 := by decide +kernel
theorem layer_positive : layer.positive := by decide +kernel
theorem region_valid : region.valid 0 := Term.valid_mu layer_valid

theorem leaf_iff (ρ : Env.{u}) (v : Obj.{u}) :
    eval ρ leaves v ↔ ∃ a h, v = atom a h := by
  simp only [leaves,eval_neg,eval_join,eval_prod,eval_top,eval_names,Ty.neg,Ty.join]
  constructor
  · intro p
    induction v using structural with
    | l a h => exact ⟨a,h,rfl⟩
    | p x y => exact (p (.inl (at_node.mpr ⟨trivial,trivial⟩))).elim
    | g I f => exact (p (.inr ⟨_,isGroup _⟩)).elim
  · rintro ⟨a,h,rfl⟩ (⟨_,_,e,_⟩|⟨_,k⟩)
    · exact atom_node e
    · exact box_atom k

theorem atom_runtime (a) (h) : atom.{u} a h = runtime a := by
  cases a <;> first | contradiction | rfl

theorem eval_region (ρ : Env.{u}) : eval ρ region = spread any := by
  apply Ty.ext
  · apply mu_least
    rintro z (h|⟨_,_,rfl,⟨x,_,rfl⟩,⟨y,_,rfl⟩⟩)
    · obtain ⟨a,k,rfl⟩ := (leaf_iff ..).mp h
      exact ⟨a,trivial,atom_runtime a k⟩
    · exact ⟨.cons x y,trivial,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    apply (eval_mu ..).mpr
    intro X c
    suffices ∀ v, X (runtime v) from this _
    let rec go (v : Val) : X (runtime v) := by
      apply c
      cases v with
      | cons a b => exact .inr (at_node.mpr ⟨go a,go b⟩)
      | _ => exact .inl ((leaf_iff ..).mpr ⟨_,_,rfl⟩)
    exact go

end ProofSTT.Foundation.Universe
