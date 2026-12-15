import ProofSTT.Foundation.Universe.Truth.Diagonal

/-! Exact gains in numerical definability at the finite stages of
the internal tower. Growth is strict until the ambient ceiling. -/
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

/-- Parameter-free definability of a smaller universe. -/
def Described (U V : Subset.{u}) :=
  ∃ d : Term, d.valid 0 ∧ within (domain V) emptyEnv d = U

def Includes (U V : Subset.{u}) := ∀ P, Pure.Defines U P → Pure.Defines V P

def Stronger (U V : Subset.{u}) := Includes U V ∧ ∃ P, Pure.Defines V P ∧ ¬Pure.Defines U P

theorem includes (c : Hereditary U) (v : Hereditary V) (m : Described U V) : Includes U V := by
  obtain ⟨d,k,q⟩ := m
  rintro P ⟨a,s,h⟩
  refine ⟨model d a,restrict_valid (domain_valid k) s,fun n => ?_⟩
  rw [nested_model v (by rw [q]; exact c),q,h]

theorem strict (h : Step U V) (m : Described U V) : Stronger U V := by
  refine ⟨includes h.src h.dst m, witness U,?_,beyond h.src⟩
  obtain ⟨d,s,k⟩ := m
  exact ⟨diagonal d,diagonal_valid s,diagonal_iff h k⟩

theorem stronger_iff (c : Hereditary U) (v : Hereditary V) (m : Described U V) :
    Stronger U V ↔ InU V U := by
  refine ⟨?_,fun h => strict ⟨c,v,h⟩ m⟩
  rintro ⟨_,P,q,r⟩
  apply (strict_iff c v).mp
  intro l
  obtain ⟨d,_,k⟩ := m
  have t : U ⊑ V := fun x p => v.recognize (bound v.toClosed _ d x (by rwa [k])) (c.names x p)
  apply r; rwa [Ty.ext t l]

theorem describe_stage (v : Hereditary V) {i} (m : stage i ⊑ V) : Described (stage i) V :=
  ⟨_,inner_valid i,(local_inner v _).trans (mask m)⟩

theorem finite_inclusion {i j} (k : i ≤ j) :
    Includes.{u} (stage i) (stage j) :=
  includes (hereditary _) (hereditary _) (describe_stage (hereditary _) (cumulative k))

theorem finite_strict {i j} (k : i < j) :
    Stronger.{u} (stage i) (stage j) ↔ Supports.{u} (i+1) := by
  rw [stronger_iff (hereditary i) (hereditary j)
    (describe_stage (hereditary j) (cumulative (Nat.le_of_lt k))),supports_iff]
  exact ⟨InU.small,fun p => stage_above p k⟩

theorem to_limit (i) :
    Stronger.{u} (stage i) limit ↔ Supports.{u} (i+1) := by
  rw [stronger_iff (hereditary i) limit_closed (describe_stage limit_closed (stage_limit i)),
    supports_iff]
  exact ⟨InU.small,fun p => (stage_in p).mono (stage_limit _)⟩

end ProofSTT.Foundation.Universe.Truth
