import ProofSTT.Foundation.Universe.Pure.Small

/-! No distinguished atom occurs in the resulting expression.
On numerals the head leaf of the input supplies its singleton. -/
namespace ProofSTT.Foundation.Universe.Pure
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Strata
open Omega.Pure (Small data ClosedAt)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

variable {A B D U V : Subset.{u}} {x y : Obj.{u}}
variable (c : Hereditary U)
open Omega.Pure.Small (expand indexed choose choose_valid translate)

def Defines (U : Subset.{u}) (P : Ty Nat) := ∃ t : Term, t.valid 0 ∧
  ∀ n, within (domain U) emptyEnv t (num n) ↔ P n

def smallify (t : Term) := choose (project t)
theorem smallify_valid (s : valid 0 a) : (smallify a).expand.valid 0 :=
  choose_valid (project_valid s).1

theorem nil_leaf : leaf (runtime.{u} .nil) := by
  rintro ⟨_,_,e,_⟩; exact atom_node e

include c

theorem anonymous_eval {i} (p : data a) (h : ρ i = one (runtime .nil)) :
    within (domain U) ρ (translate i a).expand = within (domain U) ρ a := by
  induction a generalizing ρ i <;> try simp only [data,Bool.and_eq_true] at p
  case bot => exact local_zero
  case var => rfl
  case lit v =>
    cases v <;> try contradiction
    rw [translate,expand,within,within,h]
    exact mask ((one_le ..).mpr (all_runtime c.toClosed _))
  case join l r => rw [translate,choice c,l p.1 h,r p.2 h]; rfl
  case meet l r | prod l r => rw [translate,expand,within,l p.1 h,r p.2 h]; rfl
  case neg ih => rw [translate,expand,within,ih p h]; rfl
  case all ih =>
    funext z; apply propext
    rw [translate,expand,within,within]
    apply forall_congr'; intro X
    rw [ih (ρ := push X ρ) (i := i+1) p h]
  case iUnion l r =>
    rw [translate,indexed_eq c,within,within,l p.1 h]
    funext z; apply propext
    apply exists_congr; intro x
    rw [r (ρ := push (one x) ρ) (i := i+1) p.2 h]
  all_goals contradiction

theorem identifies (ρ : Env.{u}) (n) (h : (domain U ⋒ leaf) x) :
    within (domain U) (push (one x) ρ) Small.head.expand (num n) ↔ x = runtime .nil := by
  rw [Small.head,choice c,expand,expand,within,within,local_full,expand,within,push,mask ((one_le ..).mpr h.1)]
  cases n with
  | zero =>
    rw [num_zero]
    refine ⟨fun k => ?_,fun k => .inl k.symm⟩
    rcases k with k|⟨_,_,e,_⟩
    · exact Eq.symm k
    · exact (atom_node e).elim
  | succ n =>
    rw [num_succ,Ty.join,at_node]
    constructor
    · rintro (rfl|⟨k,_⟩)
      · exact (h.2 (at_node.mpr ⟨trivial,trivial⟩)).elim
      · exact Eq.symm k
    · exact fun k => .inr ⟨k.symm,at_num c _⟩

theorem choose_iff {t} (p : data t) (ρ : Env.{u}) (n) :
    within (domain U) ρ (choose t).expand (num n) ↔ within (domain U) ρ t (num n) := by
  have k : data t.up := by rwa [Omega.Pure.data_up]
  have e := anonymous_eval (ρ := push (one (runtime .nil)) ρ) (i := 0) c k rfl
  rw [local_up] at e
  rw [choose,indexed_eq c,within,local_leaves c]
  constructor
  · rintro ⟨x,h,q,m⟩
    obtain rfl := (identifies c ρ n h).mp q
    exact (congrFun e _).mp m
  · have t : (domain U ⋒ leaf) (runtime .nil) := ⟨all_runtime c.toClosed _,nil_leaf⟩
    exact fun h => ⟨_,t,(identifies c ρ n t).mpr rfl,(congrFun e _).mpr h⟩

theorem smallify_iff (s : valid 0 a) (ρ : Env.{u}) (n) :
    within (domain U) ρ (smallify a).expand (num n) ↔ within (domain U) ρ a (num n) :=
  (choose_iff c (project_valid s).2 ρ n).trans (project_iff c s ρ n)

theorem numerical (P : Ty Nat) :
    Defines U P ↔ ∃ t : Small, t.expand.valid 0 ∧
      ∀ n, within (domain U) emptyEnv t.expand (num n) ↔ P n := by
  constructor
  · rintro ⟨t,s,h⟩
    exact ⟨smallify t,smallify_valid s,fun n => (smallify_iff c s _ _).trans (h n)⟩
  · rintro ⟨t,s,h⟩; exact ⟨t.expand,s,h⟩

omit c in
theorem outer_defs (P : Ty Nat) : Defines.{u} codes P ↔ Limit.Defines.{u} P := by
  simp only [Defines,outer,within_all,Limit.Defines]

omit c in
theorem host_numerical (P : Ty Nat) :
    Limit.Defines.{u} P ↔ ∃ t : Small, t.expand.valid 0 ∧
      ∀ n, eval emptyEnv.{u} t.expand (num n) ↔ P n := by
  rw [← outer_defs,numerical outer_hereditary,outer]
  simp only [within_all]

end ProofSTT.Foundation.Universe.Pure
