import ProofSTT.Foundation.Universe.Truth.Stack

/-! A truth table is a type of triples. The equations use actual
runtime literals, including closures. They interpret an ordinary
arrow on the runtime slice and a box only inside the lower domain. -/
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

def initial (R : Subset.{u}) := ∀ v, get R start (unary 2 v) = Ty.empty

def basic (U R : Subset.{u}) (e : Obj.{u}) :=
  get R e (unary 0 .nil) = Ty.empty ∧
  (∀ v, get R e (unary 1 v) = one (runtime v) ∧
    get R e (unary 3 v) = domain U ⋒ ∼ₜ get R e v ∧
    get R e (unary 10 v) = domain U ⋒ boxes (get R e v)) ∧
  ∀ a b, get R e (binary 5 a b) = get R e a ⋓ get R e b ∧
    get R e (binary 6 a b) = get R e a ⋒ get R e b ∧
    get R e (binary 7 a b) = product (get R e a) (get R e b) ∧
    get R e (binary 8 a b) = arrow (get R e a) (get R e b)

def variables (h : Step U V) (R : Subset.{u}) (e : Obj.{u}) :=
  ∀ A, ∀ q : A ⊑ domain U, get R (cons h q e) (unary 2 .nil) = A ∧
    ∀ v, get R (cons h q e) (unary 2 (.cons .nil v)) = get R e (unary 2 v)

def allRows (h : Step U V) (R : Subset.{u}) (e : Obj.{u}) (v : Val) : Subset.{u} :=
  fun x => ∀ A, ∀ q : A ⊑ domain U, get R (cons h q e) v x

def someRows (h : Step U V) (R : Subset.{u}) (e : Obj.{u}) (a b : Val) : Subset.{u} :=
  fun x => ∃ y, ∃ p : domain U y, get R e a y ∧
    get R (cons h ((one_le ..).mpr p) e) b x

def binders (h : Step U V) (R : Subset.{u}) (e : Obj.{u}) :=
  (∀ v, get R e (binary 4 .nil v) = allRows h R e v) ∧
  ∀ a b, get R e (binary 9 .nil (.cons a b)) = someRows h R e a b

structure Correct (h : Step U V) (R : Subset.{u}) : Prop where
  init : initial R
  ops : ∀ s, domain V s → basic U R s
  vars : ∀ s, domain V s → variables h R s
  bind : ∀ s, domain V s → binders h R s

def table (U V : Subset.{u}) : Subset.{u} := fun z =>
  ∃ e v x, z = node e (node (runtime v) x) ∧ domain V e ∧ within (domain U) (lookup e) (parse v) x

theorem at_row (k : domain V s) (v) :
    get (table U V) s v = within (domain U) (lookup s) (parse v) := by
  funext x; apply propext
  constructor
  · rintro ⟨e,w,y,p,_,m⟩
    obtain ⟨rfl,q⟩ := node_eq.mp p
    obtain ⟨t,rfl⟩ := node_eq.mp q
    rwa [runtime_inj t]
  · exact fun h => ⟨s,v,x,rfl,k,h⟩

variable (h : Step U V)
include h

theorem table_in : table U V ⊑ domain V := by
  rintro _ ⟨_,_,_,rfl,k,m⟩
  exact paired h.dst.toClosed k (paired h.dst.toClosed (all_runtime h.dst.toClosed _)
    (h.sub _ (bound h.src.toClosed _ _ _ m)))

theorem exists_correct : Correct h (table U V) := by
  constructor
  · intro v
    rw [at_row (show domain V start from all_runtime h.dst.toClosed _),lookup_start]
    exact mask (A := Ty.empty) (fun _ m => m.elim)
  · intro e k
    refine ⟨by rw [at_row k]; rfl,?_,?_⟩
    · intro v; simp only [at_row k]; exact ⟨rfl,rfl,rfl⟩
    · intro a b; simp only [at_row k]; exact ⟨rfl,rfl,rfl,rfl⟩
  · intro e k A q; constructor
    · rw [at_row (cons_in h q k),lookup_cons]
      exact mask q
    · intro v; rw [at_row k,at_row (cons_in h q k),lookup_cons]; rfl
  · intro e k; constructor
    · intro v; rw [at_row k]
      funext x; apply propext
      change (∀ A, A ⊑ domain U → within (domain U) (push A (lookup e)) (parse v) x) ↔ _
      unfold allRows
      apply forall_congr'; intro A; apply forall_congr'; intro q
      rw [at_row (cons_in h q k),lookup_cons]
    · intro a b; rw [at_row k]
      funext x; apply propext
      change (∃ y, within (domain U) (lookup e) (parse a) y ∧
        within (domain U) (push (one y) (lookup e)) (parse b) x) ↔ _
      unfold someRows
      constructor
      · rintro ⟨y,m,t⟩
        have p := bound h.src.toClosed _ _ y m
        exact ⟨y,p,by rwa [at_row k],by rw [at_row (cons_in h _ k),lookup_cons]; exact t⟩
      · rintro ⟨y,p,m,t⟩
        rw [at_row k] at m
        rw [at_row (cons_in h _ k),lookup_cons] at t
        exact ⟨y,m,t⟩

end ProofSTT.Foundation.Universe.Truth
