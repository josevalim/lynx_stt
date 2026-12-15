import ProofSTT.Foundation.Universe.Truth.Interpreter
import ProofSTT.Foundation.Universe.Program.Translate

/-! The runtime algebra and its serializer work unchanged inside any
hereditary universe, even when quantifying over all local subsets. -/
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
open Omega.Pure (Small)
open Hierarchy.Truth (Serial)
open Hierarchy.Truth.Serialization (relation entry_iff)
open Limit (code tokens tokensBody serial)

theorem program (c : Hereditary V) (ρ : Env.{u}) (t : T) :
    within (domain V) ρ (Program.base t) = eval ρ (Program.base t) := by
  have k := inhabit c.toClosed c.base
  induction t generalizing ρ with
  | bot | lit => rfl
  | var i =>
    rw [Program.base,meet,local_region c,within,eval_meet,eval_region,eval_var,absorb k]
  | neg a h =>
    rw [Program.base,meet,local_region c,neg,eval_meet,eval_region,eval_neg,h,absorb k]
  | join _ _ l r => rw [Program.base,union,eval_join,l,r]
  | meet _ _ l r => rw [Program.base,meet,eval_meet,l,r]
  | prod _ _ l r => rw [Program.base,pair,eval_prod,l,r]
  | arr _ _ l r => rw [Program.base,arr,eval_arr,l,r]
  | iUnion _ _ l r =>
    funext x; simp only [Program.base,within,eval_union,l,r]
  | all b h =>
    funext x; apply propext
    simp only [Program.base,within,eval_all,h,Program.eval_base,Program.model_push]
    constructor
    · intro p X
      have q := p (spread (slice X)) (fun v t => k v (Program.inside _ _ t))
      rwa [slice_spread] at q
    · exact fun p X _ => p X

def serializer := Program.base relation

theorem serializer_valid : serializer.valid 0 :=
  Program.base_valid Hierarchy.Truth.Serialization.closed

theorem serializer_iff (c : Hereditary V) (ρ : Env.{u}) (v : Val) (m) :
    within (domain V) ρ serializer (node (runtime v) (num m)) ↔ Serial v m := by
  rw [serializer,program c,Program.eval_base]
  change spread _ (runtime (.cons v (T.encode m))) ↔ _
  rw [at_runtime,Hierarchy.Higher.same_numeral]
  exact entry_iff ..

theorem tokens_iff (c : Hereditary V) (ρ : Env.{u}) (v : Obj.{u}) :
    within (domain V) ρ tokens v ↔ ∃ d : Small, v = runtime (code d.expand) := by
  constructor
  · intro h
    apply (local_mu c).mp h (fun x => ∃ d : Small, x = runtime (code d.expand))
    · rintro _ ⟨d,rfl⟩; exact all_runtime c.toClosed _
    have cur : within (domain V) (push (fun x => ∃ d : Small, x = runtime (code d.expand)) ρ)
        (.var 0) = (fun x => ∃ d : Small, x = runtime (code d.expand)) := by
      rw [within,push,mask (by rintro _ ⟨d,rfl⟩; exact all_runtime c.toClosed _)]
    intro z p
    simp only [tokensBody,tagged,union,pair,lit,local_numbers c,cur,
      truth,join,product,one,numerals] at p
    rcases p with ⟨_,_,rfl,rfl,⟨i,rfl⟩⟩|
      ⟨_,_,rfl,rfl,_,_,rfl,⟨l,rfl⟩,⟨r,rfl⟩⟩|
      ⟨_,_,rfl,rfl,_,_,rfl,⟨l,rfl⟩,⟨r,rfl⟩⟩|
      ⟨_,_,rfl,rfl,⟨a,rfl⟩⟩|
      ⟨_,_,rfl,rfl,_,_,rfl,rfl,⟨a,rfl⟩⟩|
      ⟨_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,⟨a,rfl⟩,rfl⟩
    · exact ⟨.var i,rfl⟩
    · exact ⟨.meet l r,rfl⟩
    · exact ⟨.prod l r,rfl⟩
    · exact ⟨.neg a,rfl⟩
    · exact ⟨.all a,rfl⟩
    · exact ⟨.test a,rfl⟩
  · rintro ⟨d,rfl⟩
    apply (local_mu c).mpr
    intro X k f
    have cur : within (domain V) (push X ρ) (.var 0) = X := mask k
    simp only [tokensBody,tagged,union,pair,lit,cur] at f
    induction d with
    | var i => exact f _ (.inl (at_node.mpr ⟨rfl,by rw [local_numbers c]; exact num_in i⟩))
    | meet _ _ l r => exact f _ (.inr (.inl (at_node.mpr ⟨rfl,at_node.mpr ⟨l,r⟩⟩)))
    | prod _ _ l r => exact f _ (.inr (.inr (.inl (at_node.mpr ⟨rfl,at_node.mpr ⟨l,r⟩⟩))))
    | neg _ h => exact f _ (.inr (.inr (.inr (.inl (at_node.mpr ⟨rfl,h⟩)))))
    | all _ h =>
      exact f _ (.inr (.inr (.inr (.inr (.inl (at_node.mpr ⟨rfl,at_node.mpr ⟨rfl,h⟩⟩))))))
    | test _ h =>
      exact f _ (.inr (.inr (.inr (.inr (.inr
        (at_node.mpr ⟨rfl,at_node.mpr ⟨rfl,at_node.mpr ⟨h,rfl⟩⟩⟩))))))

end ProofSTT.Foundation.Universe.Truth
