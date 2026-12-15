import ProofSTT.Foundation.Universe.Truth.Numbers

/-! No hereditary universe can define its own numerical diagonal.
As soon as a larger universe has a closed description of it, the
larger universe can define that same diagonal, without parameters. -/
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

def diagonal (d : Term) := refineBy numbers (notP (.iUnion tokens
  (.meet (inc (.prod (.var 0) (.var 1)) serializer)
    (inc (.var 1) (interpret d.up.up (.var 0))))))

theorem diagonal_valid {n} (s : valid n d) : (diagonal d).valid n := by
  have t := Term.weaken Limit.tokens_valid (Nat.zero_le (n+1))
  have p := Term.weaken serializer_valid (Nat.zero_le (n+2))
  have k := interpret_valid (Term.valid_up (Term.valid_up s)) (t := .var 0) (by simp [valid])
  have m := Term.weaken numbers_valid (Nat.zero_le n)
  simp [diagonal,refineBy,select,notP,diff,inc,squash,truth,valid,t,p,k,m]

def witness (U : Subset.{u}) (m : Nat) := ¬ ∃ d : Small, Serial (code d.expand) m ∧
  within (domain U) emptyEnv d.expand (num m)

theorem some_code (c : Hereditary V) :
    satisfies V ρ (.iUnion tokens b) ↔
      ∃ d : Small, satisfies V (push (one (runtime (code d.expand))) ρ) b := by
  constructor
  · rintro ⟨z,k,h⟩
    obtain ⟨d,rfl⟩ := (tokens_iff c ..).mp k
    exact ⟨d,h⟩
  · rintro ⟨d,h⟩
    exact ⟨_,(tokens_iff c ..).mpr ⟨d,rfl⟩,h⟩

theorem previous_num (c : Hereditary V) (ρ : Env.{u}) (m : Nat) (X) :
    within (domain V) (push X (push (one (num m)) ρ)) (.var 1) = one (num m) :=
  previous_runtime c ρ _ X

theorem diagonal_iff (h : Step U V) (k : within (domain V) ρ d = U) (m) :
    within (domain V) ρ (diagonal d) (num m) ↔ witness U m := by
  rw [diagonal,Relative.local_refine h.dst,local_numbers h.dst,and_iff_right (num_in m),
    local_not h.dst,some_code h.dst,witness]
  apply not_congr; apply exists_congr; intro f
  rw [local_both,local_inc h.dst,local_inc h.dst,
    interpret_code h ((local_up ..).trans ((local_up ..).trans k)) f.expand
      (current_runtime h.dst _ _),pair,current_runtime h.dst,previous_num h.dst,
    product_one,one_le,one_le,serializer_iff h.dst]

theorem beyond (c : Hereditary U) : ¬Pure.Defines U (witness U) := by
  intro k
  obtain ⟨d,_,h⟩ := (Pure.numerical c _).mp k
  obtain ⟨n,t⟩ := serial d
  have z : ¬within (domain U) emptyEnv d.expand (num n) :=
    fun m => (h _).mp m ⟨d,t,m⟩
  apply z ((h n).mpr _)
  rintro ⟨f,q,r⟩
  have e := congrArg parse (Serial.injective q t)
  rw [parse_code,parse_code] at e
  exact z (e ▸ r)

end ProofSTT.Foundation.Universe.Truth
