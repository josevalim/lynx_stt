import ProofSTT.Foundation.Locality
import ProofSTT.Algebra.Guarded

/-!
The precise role of indexed union in the presence of quantification over
all subsets. A single uniform nonemptiness test suffices to reconstruct
the entire binder. This statement is independent of the arrow semantics.
-/
namespace ProofSTT.Foundation.Boundary
open T Ty

/-- A nonbinding test represented in the syntax by a constant body. -/
def test : T := .iUnion (.var 0) top

def Detects (op : Arrow) (p : T) := ∀ ρ z, eval op ρ p z ↔ ∃ x, ρ 0 x

theorem detects_test (op : Arrow) : Detects op test := by
  intro ρ z; simp [test,any]

variable {allow : Bool} {op : Arrow} {p a b : T} {n : Nat}

theorem fragment_rename (h : fragment allow a) (r) : fragment allow (a.rename r) := by
  induction a generalizing r <;>
    simp only [fragment,rename,Bool.and_eq_true,beq_iff_eq] at h ⊢
  case iUnion a b i _ =>
    rw [h.1.2]
    exact ⟨⟨h.1.1,rfl⟩,i h.2 _⟩
  case neg _ ih => exact ih h _
  case all _ ih => exact ih h _
  all_goals first | rfl | (rename_i l u; exact ⟨l h.1 _,u h.2 _⟩)

theorem fragment_bind (h : fragment allow a) {s : Nat → T} (k : ∀ i, fragment allow (s i)) :
    fragment allow (a.bind s) := by
  have up {s : Nat → T} (m : ∀ i, fragment allow (s i)) (n) : fragment allow (liftSub s n) := by
    cases n with
    | zero => rfl
    | succ i => exact fragment_rename (m i) _
  induction a generalizing s <;>
    simp only [fragment,T.bind,Bool.and_eq_true,beq_iff_eq] at h ⊢
  case iUnion a b i _ =>
    rw [h.1.2]
    exact ⟨⟨h.1.1,rfl⟩,i h.2 k⟩
  case all _ ih => exact ih h (up k)
  case neg _ ih => exact ih h k
  case var i => exact k i
  all_goals first | rfl | (rename_i l r; exact ⟨l h.1 k,r h.2 k⟩)

theorem fragment_inst (h : fragment allow p) (e : fragment allow a) :
    fragment allow (p.inst a) :=
  fragment_bind h (fun i => by cases i; exact e; rfl)

theorem at_type (h : Detects op p) (ρ : Model) (a : T) (z : Val) :
    eval op ρ (p.inst a) z ↔ ∃ x, eval op ρ a x := by rw [eval_inst]; exact h _ _

/-- A nonempty set is a singleton iff no subset splits it in two. -/
def atomic (p : T) := T.meet p (.all (.neg
  (.meet (p.inst (.meet (.var 1) (.var 0))) (p.inst (diff (.var 1) (.var 0))))))

theorem eval_atomic (h : Detects op p) (ρ : Model) (z : Val) :
    eval op ρ (atomic p) z ↔ ∃ x, ρ 0 = one x := by
  simp only [atomic,eval_meet,h ρ z,eval_all,eval_neg,at_type h,eval_diff,eval_var,push]
  constructor
  · rintro ⟨⟨x,m⟩,k⟩
    refine ⟨x,Ty.ext (fun y u => Classical.byContradiction fun n => ?_) ((one_sub ..).mpr m)⟩
    exact k (one x) ⟨⟨x,m,rfl⟩,⟨y,u,n⟩⟩
  · rintro ⟨x,e⟩
    rw [e]
    exact ⟨⟨x,rfl⟩,by rintro X ⟨⟨_,rfl,u⟩,⟨_,rfl,n⟩⟩; exact n u⟩

/-- Quantify over a singleton subtype X of A and use X as the bound
variable in B. Neither test knows the result point. -/
def unionWith (p a b : T) := ex (.meet (atomic p)
  (.meet (.neg (p.inst (diff (.var 0) a.up))) b))

theorem eval_union (h : Detects op p) (ρ : Model) (a b : T) (z : Val) :
    eval op ρ (unionWith p a b) z ↔ eval op ρ (.iUnion a b) z := by
  simp only [unionWith,eval_ex,eval_meet,eval_atomic h,eval_neg,at_type h,
    eval_diff,eval_var,push,eval_up,eval_iUnion]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,no,m⟩
    exact ⟨x,Classical.byContradiction fun n => no ⟨x,rfl,n⟩,m⟩
  · rintro ⟨x,u,m⟩
    exact ⟨one x,⟨x,rfl⟩,by rintro ⟨_,rfl,n⟩; exact n u,m⟩

theorem fragment_union (h : fragment allow p) (e : fragment allow a) (f : fragment allow b) :
    fragment allow (unionWith p a b) := by
  simp only [unionWith,atomic,ex,fragment,Bool.and_eq_true]
  exact ⟨⟨h,fragment_inst h rfl,fragment_inst h rfl⟩,fragment_inst h
    (Bool.and_eq_true_iff.mpr ⟨rfl,fragment_rename e _⟩),f⟩

theorem scoped_union (h : p.scopedAt 1) (e : a.scopedAt n) (f : b.scopedAt (n+1)) :
    (unionWith p a b).scopedAt n := by
  have h₁ := weaken h (show 1 ≤ n+1 by omega)
  have h₂ := weaken h (show 1 ≤ n+2 by omega)
  have h₃ := weaken h (show 1 ≤ n+3 by omega)
  simp only [unionWith,atomic,ex,scopedAt,Bool.and_eq_true]
  exact ⟨⟨h₁,scoped_inst h₃ (by simp [scopedAt]),scoped_inst h₃ (by simp [diff,scopedAt])⟩,
    scoped_inst h₂ (Bool.and_eq_true_iff.mpr ⟨by simp [scopedAt],scoped_up e⟩),f⟩

def compile (p : T) : T → T
  | .join a b => .join (compile p a) (compile p b)
  | .meet a b => .meet (compile p a) (compile p b)
  | .neg a => .neg (compile p a)
  | .prod a b => .prod (compile p a) (compile p b)
  | .arr a b => .arr (compile p a) (compile p b)
  | .all b => .all (compile p b)
  | .iUnion a b => unionWith p (compile p a) (compile p b)
  | t => t

theorem eval_compile (h : Detects op p) (ρ : Model) (a : T) :
    eval op ρ (compile p a) = eval op ρ a := by
  induction a generalizing ρ with
  | iUnion a b l r =>
    funext z; apply propext
    simp only [compile,eval_union h,eval_iUnion,l,r]
  | all b ih =>
    funext z; apply propext
    simp only [compile,eval_all,ih]
  | join _ _ l r | meet _ _ l r | prod _ _ l r | arr _ _ l r =>
    rw [compile,eval,l,r]; rfl
  | neg _ ih => rw [compile,eval,ih]; rfl
  | _ => rfl

theorem fragment_compile (h : fragment allow p) (a : T) : fragment allow (compile p a) := by
  induction a <;> simp only [compile,fragment,Bool.and_eq_true] <;>
    first | rfl | assumption | exact And.intro (by assumption) (by assumption) |
      apply fragment_union h <;> assumption

theorem scoped_compile (h : p.scopedAt 1) (e : a.scopedAt n) : (compile p a).scopedAt n := by
  induction a generalizing n <;> simp only [compile,scopedAt,Bool.and_eq_true] at e ⊢
  case iUnion _ _ l r => exact scoped_union h (l e.1) (r e.2)
  case neg _ ih => exact ih e
  case all _ ih => exact ih e
  all_goals first | rfl | assumption | (rename_i l r; exact ⟨l e.1,r e.2⟩)

def Expresses (allow : Bool) (op : Arrow) := ∀ n : Nat, ∀ t : T, t.scopedAt n →
  ∃ u : T, u.scopedAt n ∧ fragment allow u ∧ ∀ ρ, eval op ρ u = eval op ρ t

theorem criterion : Expresses allow op ↔ ∃ p : T, p.scopedAt 1 ∧ fragment allow p ∧ Detects op p := by
  constructor
  · intro h
    obtain ⟨p,s,f,m⟩ := h 1 test rfl
    exact ⟨p,s,f,fun ρ z => by rw [m]; exact detects_test _ _ _⟩
  · rintro ⟨p,s,f,m⟩ _ a e
    exact ⟨compile p a,scoped_compile s e,fragment_compile f a,fun ρ => eval_compile m ρ a⟩

theorem constant_body (op : Arrow) : Expresses true op :=
  criterion.mpr ⟨test,rfl,rfl,detects_test _⟩

theorem ordinary_gap : ¬Expresses false ordinary := by
  intro h
  obtain ⟨_,_,p,e⟩ := h 1 (squash (.var 0)) rfl
  exact no_squash ⟨_,p,e⟩

/-- The earlier unrestricted contract *can* provide the uniform test. -/
theorem old_contract : Expresses false Algebra.contract := by
  apply criterion.mpr
  refine ⟨.neg (.arr (.var 0) .bot),rfl,rfl,?_⟩
  intro ρ z
  change ¬Algebra.contract (ρ 0) empty z ↔ _
  change (¬∀ x, ρ 0 x → (Cmd.call z x).Has empty) ↔ _
  simp [Cmd.Has,empty]

end ProofSTT.Foundation.Boundary
