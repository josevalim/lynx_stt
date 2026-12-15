import ProofSTT.Foundation.Omega.Pure.Eliminate

/-!
A six-constructor syntax with no literal values. The one global test
returns the entire domain for an inhabited argument, otherwise the
empty set. Its expansion is the constant-body special case of indexed
union. Only type quantification binds a variable in this presentation.
-/
namespace ProofSTT.Foundation.Omega.Pure

inductive Small where
  | var (i : Nat)
  | meet (a b : Small)
  | neg (a : Small)
  | prod (a b : Small)
  | all (body : Small)
  | test (a : Small)
  deriving DecidableEq, Repr

namespace Small
open Ty Term

def expand : Small → Term
  | .var i => .var i
  | .meet a b => .meet (expand a) (expand b)
  | .neg t => .neg (expand t)
  | .prod a b => .prod (expand a) (expand b)
  | .all b => .all (expand b)
  | .test t => .iUnion (expand t) (.neg (.all (.var 0)))

def zero := Small.all (.var 0)
def full := Small.neg zero
def leaves := Small.neg (.prod full full)
def join (a b) := Small.neg (.meet (.neg a) (.neg b))
def existsSet (b) := Small.neg (.all (.neg b))

def rename (r : Nat → Nat) : Small → Small
  | .var i => .var (r i)
  | .meet a b => .meet (rename r a) (rename r b)
  | .neg t => .neg (rename r t)
  | .prod a b => .prod (rename r a) (rename r b)
  | .all b => .all (rename (T.liftRen r) b)
  | .test t => .test (rename r t)

def shift := Small.rename Nat.succ

theorem expand_rename (r t) : (Small.rename r t).expand = (expand t).rename r := by
  induction t generalizing r <;> simp [Small.rename,expand,Term.rename, *]
  rfl

theorem expand_shift (t) : (shift t).expand = (expand t).up := expand_rename ..

theorem eval_zero (ρ) : eval ρ zero.expand = Ty.empty := by
  funext z; exact propext ⟨fun h => h Ty.empty,fun h => False.elim h⟩

theorem eval_full (ρ) : eval ρ full.expand = any := by
  rw [full,expand,eval_neg,eval_zero]
  exact eval_top ρ

theorem eval_leaves (ρ) : eval ρ leaves.expand = Reduction.Atom := by
  rw [leaves,expand,eval_neg,expand,eval_prod,eval_full]
  funext z; cases z <;> simp [product,Ty.any,Ty.neg,Reduction.Atom]

theorem eval_choice (ρ) (a b : Small) :
    eval ρ (join a b).expand = eval ρ a.expand ⋓ eval ρ b.expand := by
  funext z; apply propext
  change ¬(¬eval ρ _ z ∧ ¬eval ρ _ z) ↔ _ ∨ _
  simp [Classical.or_iff_not_imp_left]

theorem eval_test (ρ) (a : Small) (z) :
    eval ρ (Small.test a).expand z ↔ ∃ x, eval ρ a.expand x := by
  change eval ρ (.iUnion _ full.expand) z ↔ _
  simp [eval_union,eval_full,any]

def atom := Small.meet (.test (.var 0)) (.all (.neg
  (.meet (.test (.meet (.var 1) (.var 0))) (.test (.meet (.var 1) (.neg (.var 0)))))))

theorem eval_atom (ρ : Env) (z) : eval ρ atom.expand z ↔ ∃ x, ρ 0 = one x := by
  let a := Small.test (.meet (.var 1) (.var 0))
  let b := Small.test (.meet (.var 1) (.neg (.var 0)))
  change (eval ρ (Small.test (.var 0)).expand z ∧ ∀ X, ¬
    (eval (push X ρ) a.expand z ∧ eval (push X ρ) b.expand z)) ↔ _
  simp only [a,b,eval_test]
  simp only [expand,eval_meet,Ty.meet,eval_neg,Ty.neg,eval_var,push]
  constructor
  · rintro ⟨⟨x,m⟩,k⟩
    refine ⟨x,Ty.ext (fun y u => Classical.byContradiction fun n => ?_) ((Hierarchy.one_le ..).mpr m)⟩
    exact k (one x) ⟨⟨x,m,rfl⟩,⟨y,u,n⟩⟩
  · rintro ⟨x,e⟩
    rw [e]
    exact ⟨⟨x,rfl⟩,by rintro X ⟨⟨_,rfl,u⟩,⟨_,rfl,n⟩⟩; exact n u⟩

def indexed (a b : Small) :=
  existsSet (.meet atom (.meet (.neg (.test (.meet (.var 0) (.neg a.shift)))) b))

theorem eval_indexed (ρ) (a b : Small) :
    eval ρ (indexed a b).expand = eval ρ (.iUnion a.expand b.expand) := by
  funext z; apply propext
  let t := Small.test (.meet (.var 0) (.neg a.shift))
  change eval ρ (ex (.meet atom.expand (.meet (.neg t.expand) b.expand))) z ↔ _
  simp only [eval_ex,eval_meet,Ty.meet,eval_atom,eval_neg,Ty.neg,t,eval_test,
    show (Small.meet (.var 0) (.neg a.shift)).expand = .meet (.var 0) (.neg a.expand.up) from
      by rw [expand,expand,expand,expand_shift],eval_var,push,eval_up,eval_union]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,no,m⟩
    exact ⟨x,Classical.byContradiction fun n => no ⟨x,rfl,n⟩,m⟩
  · rintro ⟨x,u,m⟩
    exact ⟨one x,⟨x,rfl⟩,by rintro ⟨_,rfl,n⟩; exact n u,m⟩

theorem valid_indexed {n} {a b : Small} (l : a.expand.valid n) (r : b.expand.valid (n+1)) :
    (indexed a b).expand.valid n := by
  simp [indexed,existsSet,atom,expand,expand_shift,valid,l,r]

end Small
end ProofSTT.Foundation.Omega.Pure
