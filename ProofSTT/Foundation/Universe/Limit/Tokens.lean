import ProofSTT.Foundation.Universe.Limit.Interpreter
import ProofSTT.Foundation.Omega.Pure.Anonymous

/-! Quotes of a numerically universal fragment. Restricting to these
quotes avoids assumptions about a serializer for arbitrary closures
or about evaluation of malformed terms. -/
namespace ProofSTT.Foundation.Universe.Limit

open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Hierarchy (Domain SetAt Tier)
universe u
open Omega.Pure (Small)
open Hierarchy.Truth (Serial)

theorem data (d : Small) : Hierarchy.Rank.Numeric.data (Omega.Ceiling.raw d.expand) := by
  induction d <;> simp [Small.expand,Omega.Ceiling.raw,Hierarchy.Rank.Numeric.data, *]

theorem serial (d : Small) : ∃ m, Serial (code d.expand) m :=
  Hierarchy.Rank.Numeric.serial (data d)

def tokensBody :=
  let v := Term.var 0
  let pairCode (k) := tagged k (.prod v v)
  Term.join (tagged 2 numbers) (.join (pairCode 6) (.join (pairCode 7)
    (.join (tagged 3 v) (.join (tagged 4 (.prod truth v))
      (tagged 9 (.prod truth (.prod v (.lit (code Small.full.expand)))))))))

def tokens := mu tokensBody
theorem tokens_valid : tokens.valid 0 := by decide +kernel
theorem tokens_positive : tokensBody.positive := by decide +kernel

theorem tokens_iff (ρ : Env.{u}) (v : Obj.{u}) :
    eval ρ tokens v ↔ ∃ d : Small, v = runtime (code d.expand) := by
  constructor
  · intro h
    apply (eval_mu ..).mp h (fun x => ∃ d : Small, x = runtime (code d.expand))
    intro z p
    simp only [tokensBody,tagged,eval_join,eval_prod,eval_lit,eval_numbers,eval_var,push,
      eval_truth,join,product,one,numerals] at p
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
    apply (eval_mu ..).mpr
    intro X c
    induction d with
    | var i => exact c _ (.inl (at_node.mpr ⟨rfl,by rw [eval_numbers]; exact num_in i⟩))
    | meet _ _ l r => exact c _ (.inr (.inl (at_node.mpr ⟨rfl,at_node.mpr ⟨l,r⟩⟩)))
    | prod _ _ l r => exact c _ (.inr (.inr (.inl (at_node.mpr ⟨rfl,at_node.mpr ⟨l,r⟩⟩))))
    | neg _ h => exact c _ (.inr (.inr (.inr (.inl (at_node.mpr ⟨rfl,h⟩)))))
    | all _ h =>
      exact c _ (.inr (.inr (.inr (.inr (.inl (at_node.mpr ⟨rfl,at_node.mpr ⟨rfl,h⟩⟩))))))
    | test _ h =>
      exact c _ (.inr (.inr (.inr (.inr (.inr
        (at_node.mpr ⟨rfl,at_node.mpr ⟨rfl,at_node.mpr ⟨h,rfl⟩⟩⟩))))))

end ProofSTT.Foundation.Universe.Limit
