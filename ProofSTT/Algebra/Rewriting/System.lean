import ProofSTT.Algebra.Rewriting.Pattern

/-! A finite set of root rewrite rules. The two sides of each rule share
variables. There is no bound on the number of steps or the size of the tree.
Variables confined to the right side can introduce arbitrary guesses. -/
namespace ProofSTT.Algebra.Rewriting
open Ty

abbrev System := List (Tree × Tree)
variable {α : Type}

def Instance (D : Data α) (p : Tree) (x : α) := ∃ θ, x = p.eval D θ

def Step (D : Data α) (M : System) (x y : α) :=
  ∃ p q, (p,q) ∈ M ∧ ∃ θ, x = p.eval D θ ∧ y = q.eval D θ

inductive Reach (D : Data α) (M : System) : α → α → Prop
  | done {x} : Reach D M x x
  | more {x y z} : Step D M x y → Reach D M y z → Reach D M x z

def Possible (D : Data α) (M : System) (start goal : Tree) :=
  ∃ x y, Instance D start x ∧ Reach D M x y ∧ Instance D goal y

def stepTest : System → Test
  | [] => .bot
  | (a,b) :: M => .join (Tree.pair a b).compile (stepTest M)

theorem stepTest_iff (D : Data α) (M : System) (S : Ty α) (v : α) :
    (stepTest M).holds D S v ↔ ∃ x y, v = D.pair x y ∧ Step D M x y := by
  induction M with
  | nil => simp [stepTest,Test.holds,empty,Step]
  | cons r M ih =>
    obtain ⟨a,b⟩ := r
    rw [stepTest,Test.holds]
    simp only [Ty.join,Tree.compile_iff,Tree.eval,ih]
    constructor
    · rintro (⟨θ,rfl⟩|⟨x,y,rfl,p,q,m,w⟩)
      · exact ⟨_,_,rfl,a,b,.head _,θ,rfl,rfl⟩
      · exact ⟨_,_,rfl,p,q,.tail _ m,w⟩
    · rintro ⟨x,y,rfl,p,q,m,θ,rfl,rfl⟩
      rcases List.mem_cons.mp m with e|k
      · cases e; exact .inl ⟨θ,rfl⟩
      · exact .inr ⟨_,_,rfl,p,q,k,θ,rfl,rfl⟩

theorem step_iff (D : Data α) (M : System) (S : Ty α) (x y : α) :
    (stepTest M).holds D S (D.pair x y) ↔ Step D M x y := by
  rw [stepTest_iff]
  constructor
  · rintro ⟨u,v,e,h⟩
    obtain ⟨rfl,rfl⟩ := D.inj e
    exact h
  · exact fun h => ⟨_,_,rfl,h⟩

def Test.bound : Test → Bool
  | .var => false
  | .pair a b | .meet a b | .join a b => a.bound && b.bound
  | .neg a => a.bound
  | _ => true

theorem Test.scope (a : Test) (n : Nat) (k : a.bound ∨ 0 < n) :
    a.type.scopedAt n := by
  induction a generalizing n with
  | var => simpa [type,T.scopedAt] using (k.resolve_left (by decide))
  | pair a b i j | meet a b i j | join a b i j =>
    simp only [bound,Bool.and_eq_true] at k
    simp [type,T.scopedAt,i n (k.imp_left And.left),j n (k.imp_left And.right)]
  | neg a i => exact i _ k
  | all b i => exact i _ (.inr (Nat.zero_lt_succ n))
  | _ => rfl

theorem Tree.shape_bound (p : Tree) :
    (p.shape (fun _ => .top)).bound := by
  induction p <;> simp [shape,Test.bound, *] <;> rfl

theorem Tree.compile_bound (p : Tree) : p.compile.bound := by
  unfold compile
  induction p.arity with
  | zero => exact p.shape_bound
  | succ n ih => simp [check,Test.bound,compare,ih]

theorem step_bound (M : System) : (stepTest M).bound := by
  induction M with
  | nil => rfl
  | cons r M i => cases r; simp [stepTest,Test.bound,i,Tree.compile_bound]

end ProofSTT.Algebra.Rewriting
