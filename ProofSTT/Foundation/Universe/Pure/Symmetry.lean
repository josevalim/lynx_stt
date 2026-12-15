import ProofSTT.Foundation.Universe.Pure.Anonymous
import ProofSTT.Foundation.Universe.Reduction.Boundary

/-! Any non-pair leaf can take the role of []. A six-form term
commutes with this exchange, even under full type quantification. -/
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
open Reduction (swap pull adjust)

noncomputable def act (x : Obj.{u}) : Shape.{u} → Obj.{u}
  | .leaf v h => swap (runtime .nil) x (atom v h)
  | .family I f => swap (runtime .nil) x (name (.family I f))
  | .pair a b => node (act x a) (act x b)

theorem act_congr (x : Obj.{u}) {a b} (e : Shape.same a b) : act x a = act x b := by
  induction a generalizing b with
  | leaf | family =>
    cases b <;> first | contradiction | exact congrArg (swap (runtime .nil) x) (name_eq.mpr e)
  | pair a w l r =>
    cases b with
      | pair => exact node_eq.mpr ⟨l e.1,r e.2⟩
      | _ => contradiction

noncomputable def exchange (x z : Obj.{u}) := act x (rep z)

theorem exchange_name (x : Obj.{u}) (s) : exchange x (name s) = act x s := act_congr x (rep_name _)

theorem exchange_node (x a b : Obj.{u}) :
    exchange x (node a b) = node (exchange x a) (exchange x b) := exchange_name _ _

theorem exchange_leaf (h : leaf y) : exchange x y = swap (runtime .nil) x y := by
  induction y using structural with
  | l | g => exact exchange_name _ _
  | p a b => exact (h (at_node.mpr ⟨trivial,trivial⟩)).elim

theorem exchange_nil (x : Obj.{u}) : exchange x (runtime .nil) = x := by
  rw [exchange_leaf nil_leaf,swap,ite_eq_left rfl]

theorem cases_obj (y : Obj.{u}) : leaf y ∨ ∃ a b, y = node a b := by
  induction y using structural with
  | l => exact .inl (by rintro ⟨_,_,e,_⟩; exact atom_node e)
  | p a b => exact .inr ⟨_,_,rfl⟩
  | g I f => exact .inl (unused ⟨_,isGroup _⟩).1

variable (h : (domain U ⋒ leaf) x)
include h

theorem leaf_swap (p : leaf y) : leaf (exchange x y) := by
  rw [exchange_leaf p,swap]
  split
  · exact h.2
  split
  · exact nil_leaf
  exact p

theorem involution (y) : exchange x (exchange x y) = y := by
  have t {z : Obj.{u}} (p : leaf z) : exchange x (exchange x z) = z := by
    rw [exchange_leaf (leaf_swap h p),exchange_leaf p,swap]
    by_cases q : z = runtime .nil
    · subst z; by_cases m : x = runtime .nil <;> simp [swap,m]
    by_cases k : z = x
    · subst z; simp [swap,q]
    · simp [swap,q,k]
  induction y using structural with
  | l => exact t (by rintro ⟨_,_,e,_⟩; exact atom_node e)
  | g I f => exact t (unused ⟨_,isGroup f⟩).1
  | p a b l r => rw [exchange_node,exchange_node,l,r]

theorem exchange_product (A B : Subset.{u}) (y) :
    product A B (exchange x y) ↔ product (pull (exchange x) A) (pull (exchange x) B) y := by
  rcases cases_obj y with t|⟨a,b,rfl⟩
  · have s {C D : Subset.{u}} {z : Obj.{u}} (m : leaf z) : ¬product C D z := by
      rintro ⟨a,b,rfl,_⟩; exact m (at_node.mpr ⟨trivial,trivial⟩)
    exact iff_of_false (s (leaf_swap h t)) (s t)
  · rw [exchange_node,at_node,at_node]; rfl

include c

theorem exchange_domain (y) : domain U (exchange x y) ↔ domain U y := by
  have t {z} (p : leaf z) : domain U z → domain U (exchange x z) := by
    intro k; rw [exchange_leaf p,swap]
    split; exact h.1
    split; exact all_runtime c.toClosed _
    exact k
  have m (z) (p : leaf z) : domain U (exchange x z) ↔ domain U z :=
    ⟨fun k => by simpa only [involution h] using t (leaf_swap h p) k,t p⟩
  induction y using structural with
  | l => exact m _ (by rintro ⟨_,_,e,_⟩; exact atom_node e)
  | g I f => exact m _ (unused ⟨_,isGroup f⟩).1
  | p a b l r => rw [exchange_node,c.at_pair,c.at_pair]; exact and_congr l r

theorem symmetry (s : Small) (ρ : Env.{u}) (z) :
    within (domain U) ρ s.expand (exchange x z) ↔
      within (domain U) (adjust (exchange x) ρ) s.expand z := by
  induction s generalizing ρ z with
  | var => exact and_congr (exchange_domain c h z) Iff.rfl
  | meet _ _ l r => exact and_congr (l ρ z) (r ρ z)
  | neg _ ih => exact and_congr (exchange_domain c h z) (not_congr (ih ρ z))
  | prod b d l r =>
    have p : pull (exchange x) (within (domain U) ρ b.expand) =
        within (domain U) (adjust (exchange x) ρ) b.expand := funext fun _ => propext (l ρ _)
    have q : pull (exchange x) (within (domain U) ρ d.expand) =
        within (domain U) (adjust (exchange x) ρ) d.expand := funext fun _ => propext (r ρ _)
    rw [Small.expand,within,within,exchange_product h,p,q]
  | test b ih =>
    rw [test,test,exchange_domain c h]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨y,k⟩; exact ⟨exchange x y,(ih _ _).mp (by rwa [involution h])⟩
    · rintro ⟨y,k⟩; exact ⟨exchange x y,(ih _ _).mpr k⟩
  | all b ih =>
    have sub {A} (k : A ⊑ domain U) : pull (exchange x) A ⊑ domain U :=
      fun z p => (exchange_domain c h z).mp (k _ p)
    rw [Small.expand,within,within]
    constructor
    · intro m A k
      have e : pull (exchange x) (pull (exchange x) A) = A := by
        funext y; rw [pull,pull,involution h]
      have t := (ih _ z).mp (m _ (sub k))
      rwa [Reduction.adjust_push,e] at t
    · intro m A k; apply (ih _ z).mpr; rw [Reduction.adjust_push]; exact m _ (sub k)

end ProofSTT.Foundation.Universe.Pure
