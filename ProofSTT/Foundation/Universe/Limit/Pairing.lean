import ProofSTT.Foundation.Universe.Limit.Embedding

/-! Pair closure, successors of the finite ranks, and mixed pairs. -/
namespace ProofSTT.Foundation.Universe.Limit
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u

def hull (s : Term) := mu (.join s.up (.prod (.var 0) (.var 0)))
def above (i s : Term) := hull (.prod i (powerTy s))

inductive Pairing (S : Subset.{u}) : Obj.{u} → Prop
  | start {x} : S x → Pairing S x
  | pair {x y} : Pairing S x → Pairing S y → Pairing S (node x y)

def level (i : Nat) : Subset.{u} := follow (embed i) any
def successor (i : Nat) (S : Subset.{u}) := Pairing (product (one (num i)) (power S))

variable {ρ : Env.{u}} {A B : Subset.{u}} {i : Nat} {s j : Term}

theorem Pairing.mono (h : A ⊑ B) : Pairing A ⊑ Pairing B := by
  intro x p; induction p with
  | start m => exact .start (h _ m)
  | pair _ _ p q => exact .pair p q

theorem successor_mono (i) (h : A ⊑ B) : successor i A ⊑ successor i B := by
  apply Pairing.mono
  apply product_mono (Ty.refl _)
  rintro _ ⟨_,m,k⟩; exact ⟨_,Ty.trans m h,k⟩

theorem eval_hull (ρ : Env.{u}) (s) : eval ρ (hull s) = Pairing (eval ρ s) := by
  apply Ty.ext
  · apply mu_least
    rintro z (h|⟨_,_,rfl,u,v⟩)
    · rw [eval_up] at h; exact .start h
    · exact .pair u v
  · intro z k
    apply (eval_mu ..).mpr
    intro X c
    induction k with
    | start m => exact c _ (.inl (by rw [eval_up]; exact m))
    | pair _ _ h k => exact c _ (.inr (at_node.mpr ⟨h,k⟩))

theorem eval_above (h : eval ρ j = one (num i)) :
    eval ρ (above j s) = successor i (eval ρ s) := by
  rw [above,eval_hull,eval_prod,eval_power,h]; rfl

theorem lower_image (h : A ⊑ level i) : follow (embed i) (fun x => A (embed i x)) = A := by
  apply Ty.ext
  · rintro _ ⟨x,k,rfl⟩; exact k
  · intro x p; obtain ⟨y,_,rfl⟩ := h _ p; exact ⟨y,p,rfl⟩

theorem rank_step (i) : successor.{u} i (level i) = level (i+1) := by
  apply Ty.ext
  · intro z k
    induction k with
    | start p =>
      obtain ⟨_,_,rfl,rfl,⟨A,h,t⟩⟩ := p
      let S : SetAt i := fun x => A (embed i x)
      refine ⟨Hierarchy.box S,trivial,congrArg (node (num i)) ?_⟩
      have m := (follows (embed i) S).witness
      have e : follow (embed i) S = A := lower_image h
      exact box_unique t ((congrFun (congrArg boxes e) _).mp m)
    | pair _ _ l r =>
      obtain ⟨x,_,rfl⟩ := l
      obtain ⟨y,_,rfl⟩ := r
      exact ⟨Hierarchy.node (i+1) x y,trivial,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    change Tier (Domain i) at x
    induction x with
    | box X =>
      apply Pairing.start
      refine at_node.mpr ⟨rfl,_,?_,(follows (embed i) X).witness⟩
      rintro _ ⟨v,_,rfl⟩; exact ⟨v,trivial,rfl⟩
    | pair a b p q => exact .pair (p trivial) (q trivial)

def allLevels : Subset.{u} := fun x => ∃ i, level i x
def carrier : Subset.{u} := follow send any

theorem mixed : Pairing.{u} allLevels = carrier := by
  apply Ty.ext
  · intro z k
    induction k with
    | start p =>
      obtain ⟨i,x,_,rfl⟩ := p
      exact ⟨_,trivial,(send_embed i x).symm⟩
    | pair _ _ l r =>
      obtain ⟨x,_,rfl⟩ := l
      obtain ⟨y,_,rfl⟩ := r
      exact ⟨.pair x y,trivial,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    induction x with
    | base v h => exact .start ⟨0,v,trivial,atom_runtime v h⟩
    | box i X => exact .start ⟨i+1,Hierarchy.box X,trivial,rfl⟩
    | pair a b p q => exact .pair (p trivial) (q trivial)

theorem carrier_small : IsSmall.{u} carrier := follows _ _
theorem level_small (i) : IsSmall.{u} (level i) := follows _ _

end ProofSTT.Foundation.Universe.Limit
