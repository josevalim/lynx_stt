import ProofSTT.Foundation.Universe.Truth.Comparison

/-! A single closed expression diagonal across all the finite
stages of the Tarski tower. The ambient model can define a set
beyond all these stages exactly when it is none of them. -/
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

def allDiagonal := refineBy numbers (notP (.iUnion numbers (.iUnion tokens
  (.meet (inc (.prod (.prod (.var 1) (.var 0)) (.var 2)) serializer)
    (inc (.var 2) (interpret (towerAt (.var 1)) (.var 0)))))))

theorem all_valid : allDiagonal.valid 0 := by
  have t := Term.weaken Limit.tokens_valid (show 0 ≤ 2 by decide)
  have p := Term.weaken serializer_valid (show 0 ≤ 3 by decide)
  have j : valid 3 (towerAt (.var 1)) := by decide +kernel
  have k := interpret_valid j (t := .var 0) (by decide)
  have m := Term.weaken numbers_valid (show 0 ≤ 1 by decide)
  simp [allDiagonal,refineBy,select,notP,diff,inc,squash,truth,valid,t,p,k,m,numbers_valid]

def allWitness (m : Nat) := ¬ ∃ (i : Nat) (d : Small),
  Serial (.cons (T.encode i) (code d.expand)) m ∧
  within (domain (stage.{u} i)) emptyEnv d.expand (num m)

theorem some_number (c : Hereditary V) :
    satisfies V ρ (.iUnion numbers b) ↔
      ∃ i, satisfies V (push (one (num i)) ρ) b := by
  constructor
  · rintro ⟨z,k,h⟩
    obtain ⟨i,rfl⟩ := (local_numbers c ▸ k : numerals z)
    exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨_,by rw [local_numbers c]; exact num_in i,h⟩

theorem serial_pair (c : Hereditary V) (ρ : Env.{u}) (i m) (t : Term) :
    within (domain V) ρ serializer (node (node (num i) (runtime (code t))) (num m)) ↔
      Serial (.cons (T.encode i) (code t)) m :=
  serializer_iff c ρ (.cons (T.encode i) (code t)) m

theorem all_iff (c : Hereditary V) (h : ¬ finite V) (ρ : Env.{u}) (m) :
    within (domain V) ρ allDiagonal (num m) ↔ allWitness.{u} m := by
  rw [allDiagonal,Relative.local_refine c,local_numbers c,and_iff_right (num_in m),
    local_not c,some_number c,allWitness]
  apply not_congr; apply exists_congr; intro i
  rw [some_code c]
  apply exists_congr; intro f
  have step : Step (stage i) V := ⟨hereditary i,c,
    Classical.byContradiction fun t => h ((finite_iff c).mpr fun q => t (q i))⟩
  have n (X Y) : within (domain V) (push X (push Y (push (one (num m)) ρ))) (.var 2) =
      one (num m) := current_runtime c ρ _
  have j (X) : within (domain V) (push X (push (one (num i)) (push (one (num m)) ρ)))
      (towerAt (.var 1)) = stage i := by
    rw [local_at c (previous_num c _ i X),mask (contains step.src c step.strict)]
  rw [local_both,local_inc c,local_inc c,interpret_code step (j _) f.expand
      (current_runtime c _ _),pair,pair,current_runtime c,previous_num c,n,
    product_one,product_one,one_le,one_le,serial_pair c]

theorem serial_num (i : Nat) : ∃ n, Serial (T.encode i) n := by
  induction i with
  | zero => exact ⟨_,.nil⟩
  | succ i ih => obtain ⟨_,k⟩ := ih; exact ⟨_,.pair .nil k⟩

theorem beyond_every (i : Nat) : ¬ Pure.Defines (stage.{u} i) allWitness.{u} := by
  intro k
  obtain ⟨d,_,h⟩ := (Pure.numerical (hereditary i) _).mp k
  obtain ⟨a,p⟩ := serial_num i
  obtain ⟨b,t⟩ := serial d
  let n := Algebra.Upper.pack a b + 1
  have z : ¬within (domain (stage.{u} i)) emptyEnv d.expand (num n) :=
    fun m => (h _).mp m ⟨i,d,.pair p t,m⟩
  apply z ((h n).mpr _)
  rintro ⟨j,f,q,r⟩
  obtain ⟨l,u⟩ := Val.cons.inj (Serial.injective q (.pair p t))
  have e := congrArg parse u
  rw [parse_code,parse_code] at e
  rw [numeral_inj l,e] at r
  exact z r

def Uniform (V : Subset.{u}) :=
  ∃ P, Pure.Defines V P ∧ ∀ i, ¬ Pure.Defines (stage.{u} i) P

theorem uniform_iff (c : Hereditary V) : Uniform V ↔ ¬ finite V := by
  constructor
  · rintro ⟨_,p,q⟩ ⟨i,rfl⟩; exact q i p
  · exact fun h => ⟨_,⟨allDiagonal,all_valid,all_iff c h _⟩,beyond_every⟩

theorem at_limit : Uniform.{u} limit ↔ ∀ i, Supports.{u} i := by
  rw [uniform_iff limit_closed,finite_iff limit_closed,Classical.not_not,tower_strict]

theorem at_host : Uniform.{u} codes ↔ ∀ i, Supports.{u} i := by
  rw [uniform_iff outer_hereditary,finite_iff outer_hereditary,Classical.not_not]
  constructor
  · intro k i
    cases i with
    | zero => exact ground
    | succ i => exact supports_iff.mpr (k i).small
  · intro h i; exact (tower_strict.mp h i).mono limit_closed.names

end ProofSTT.Foundation.Universe.Truth
