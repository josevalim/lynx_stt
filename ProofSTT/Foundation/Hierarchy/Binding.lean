import ProofSTT.Foundation.Hierarchy.Syntax

/-! Capture-avoiding substitution in the mixed-rank stack. A variable
may only be instantiated by an expression of the level it was given. -/
namespace ProofSTT.Foundation.Hierarchy.Term

def rename (r : Nat → Nat) : Term → Term
  | .var n => .var (r n)
  | .join a b => .join (rename r a) (rename r b)
  | .meet a b => .meet (rename r a) (rename r b)
  | .prod a b => .prod (rename r a) (rename r b)
  | .arr a b => .arr (rename r a) (rename r b)
  | .neg a => .neg (rename r a)
  | .iUnion j a b => .iUnion j (rename r a) (rename (T.liftRen r) b)
  | .all j b => .all j (rename (T.liftRen r) b)
  | .box a => .box (rename r a)
  | t => t

def up := rename Nat.succ
def under := rename (T.liftRen Nat.succ)

def liftSub (s : Nat → Term) := push (.var 0) (fun i => (s i).up)

def bind (s : Nat → Term) : Term → Term
  | .var n => s n
  | .join a b => .join (bind s a) (bind s b)
  | .meet a b => .meet (bind s a) (bind s b)
  | .prod a b => .prod (bind s a) (bind s b)
  | .arr a b => .arr (bind s a) (bind s b)
  | .neg a => .neg (bind s a)
  | .iUnion j a b => .iUnion j (bind s a) (bind (liftSub s) b)
  | .all j b => .all j (bind (liftSub s) b)
  | .box a => .box (bind s a)
  | t => t

def inst (b x : Term) := b.bind (push x Term.var)

theorem eval_rename (ρ : Assignment) (i : Nat) (r : Nat → Nat) (t : Term) :
    eval ρ i (t.rename r) = eval (ρ ∘ r) i t := by
  have eq {j} (A : SetAt j) (ρ : Assignment) (r : Nat → Nat) :
      add A ρ ∘ T.liftRen r = add A (ρ ∘ r) := by
    funext k; cases k <;> rfl
  induction t generalizing ρ i r <;> cases i <;> simp [eval,rename, *] <;> rfl

@[simp] theorem eval_up (ρ : Assignment) (i : Nat) (t : Term) {j} (X : SetAt j) :
    eval (add X ρ) i t.up = eval ρ i t := eval_rename _ _ _ _

theorem eval_under (ρ : Assignment) (i : Nat) (t : Term) {j k} (X : SetAt j) (Y : SetAt k) :
    eval (add Y (add X ρ)) i t.under = eval (add Y ρ) i t := by
  rw [under,eval_rename]
  congr 1
  funext n; cases n <;> rfl

theorem eval_bind (ρ : Assignment) (i : Nat) (s : Nat → Term) (t : Term) :
    eval ρ i (t.bind s) = eval (fun n j => eval ρ j (s n)) i t := by
  have eq {j} (A : SetAt j) (ρ : Assignment) (s : Nat → Term) :
      (fun n k => eval (add A ρ) k (liftSub s n)) = add A (fun n k => eval ρ k (s n)) := by
    funext n k
    cases n with
    | zero => rfl
    | succ i => exact eval_up ..
  induction t generalizing ρ i s <;> cases i <;> simp [eval,bind, *] <;> rfl

variable {Γ Δ : Scope} {i j : Nat} {b x : Term}

theorem eval_inst (ρ : Assignment) (h : b.valid (j::Γ) i) (x : Term) :
    eval ρ i (b.inst x) = eval (add (eval ρ j x) ρ) i b := by
  rw [inst,eval_bind]
  apply agree h
  intro n k u
  cases n with
  | zero =>
    have e : j = k := Option.some.inj u
    subst k; exact (add_here ..).symm
  | succ => rfl

theorem valid_rename (h : b.valid Γ i) {r : Nat → Nat}
    (k : ∀ n j, Γ[n]? = some j → Δ[r n]? = some j) : (b.rename r).valid Δ i := by
  have ext {Γ Δ : Scope} {r : Nat → Nat} (e : ∀ (n j : Nat), Γ[n]? = some j → Δ[r n]? = some j)
      (a : Nat) : ∀ n j, (a::Γ)[n]? = some j → (a::Δ)[T.liftRen r n]? = some j := by
    rintro (_|n) j u
    · exact u
    · exact e n j u
  induction b generalizing Γ Δ i r <;>
    simp only [valid,rename,Bool.and_eq_true,beq_iff_eq] at h ⊢
  case box a ih => cases i <;> first | contradiction | exact ih h k
  case arr a b l q => exact ⟨⟨h.1.1,l h.1.2 k⟩,q h.2 k⟩
  all_goals first | assumption | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem valid_up (h : b.valid Γ i) (j : Nat) : b.up.valid (j::Γ) i :=
  valid_rename h (fun _ _ => id)

theorem valid_append (h : b.valid Γ i) (Δ : Scope) : b.valid (Γ ++ Δ) i := by
  have e : b.rename id = b := by
    have t : T.liftRen id = id := by funext n; cases n <;> rfl
    clear h; induction b <;> simp [rename, *]
  rw [← e]
  apply valid_rename h
  intro n j u
  have k : n < Γ.length := by
    apply Classical.byContradiction; intro v
    rw [List.getElem?_eq_none (by omega)] at u
    contradiction
  rw [id,List.getElem?_append_left k]; exact u

theorem valid_bind (h : b.valid Γ i) {s : Nat → Term}
    (k : ∀ n j, Γ[n]? = some j → (s n).valid Δ j) : (b.bind s).valid Δ i := by
  have ext {Γ Δ : Scope} {s : Nat → Term}
      (e : ∀ (n j : Nat), Γ[n]? = some j → (s n).valid Δ j)
      (a : Nat) : ∀ n j, (a::Γ)[n]? = some j → (liftSub s n).valid (a::Δ) j := by
    rintro (_|n) j u
    · simp [valid,liftSub,push,Option.some.inj u]
    · exact valid_up (e n j u) a
  induction b generalizing Γ Δ i s <;>
    simp only [valid,bind,Bool.and_eq_true,beq_iff_eq] at h ⊢
  case box a ih => cases i <;> first | contradiction | exact ih h k
  case arr a b l q => exact ⟨⟨h.1.1,l h.1.2 k⟩,q h.2 k⟩
  all_goals first | assumption | (try constructor) <;> solve_by_elim [And.left, And.right]

theorem valid_inst (h : b.valid (j::Γ) i) (k : x.valid Γ j) : (b.inst x).valid Γ i := by
  apply valid_bind h
  rintro (_|n) v u
  · have e : j = v := Option.some.inj u
    subst v; exact k
  · simpa [valid,push] using u

theorem self_forbidden (Γ : Scope) (n i : Nat) :
    ¬ ((Term.var n).valid Γ (i+1) ∧ (Term.box (.var n)).valid Γ (i+1)) := by
  simp [valid]; grind

end ProofSTT.Foundation.Hierarchy.Term
