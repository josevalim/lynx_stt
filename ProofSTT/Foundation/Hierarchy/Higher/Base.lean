import ProofSTT.Foundation.Hierarchy.Higher.Coding
import ProofSTT.Foundation.Arithmetic
import ProofSTT.Foundation.Hierarchy.Recursion

/-! Base sorts of finite-type arithmetic. Numerals use the unary
encoding from the arithmetic comparison. Truth values can themselves
be arguments and results. The only two such values are [] and :false. -/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Ty

/-- The extra value binder in the successor layer exposes the
predecessor when replaying an induction step. -/
def natLayer := Term.join truth (.iUnion 0 (.var 0) (.prod truth (.var 0)))
def numbers := mu 0 natLayer

theorem numbers_iff (ρ : Assignment) (z : Domain 0) :
    eval ρ 0 numbers z ↔ ∃ n, z = Algebra.T.encode n := by
  have layer (X : SetAt 0) (v : Domain 0) :
      eval (add X ρ) 0 natLayer v ↔ v = Val.nil ∨ ∃ w, X w ∧ v = Val.cons .nil w := by
    simp only [natLayer,eval_join,eval_truth,eval_iUnion,eval_var,add_here,eval_prod]
    refine or_congr Iff.rfl (exists_congr fun w => and_congr_right fun _ => ?_)
    rw [product_one (i := 0)]; rfl
  rw [numbers,eval_mu]
  constructor
  · intro h
    apply h (fun w => ∃ n, w = Algebra.T.encode n)
    intro w k
    rcases (layer ..).mp k with rfl|⟨_,⟨n,rfl⟩,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨n+1,rfl⟩
  · rintro ⟨n,rfl⟩ X step
    induction n with
    | zero => exact step _ ((layer ..).mpr (.inl rfl))
    | succ n ih => exact step _ ((layer ..).mpr (.inr ⟨_,ih,rfl⟩))

theorem same_numeral (n : Nat) : T.encode n = Algebra.T.encode n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Val.cons .nil) ih

theorem same_naturals (ρ : Assignment) : eval ρ 0 numbers = eval ρ 0 (base T.nat) := by
  funext z; apply propext
  rw [numbers_iff,base_eval,T.nat_den]
  simp only [same_numeral]

def bits := Term.join truth (.lit (.atom "false"))
def read (b : Term) := inc 0 b truth
def decideP (p : Term) := Term.join (select p truth) (select (notP p) (.lit (.atom "false")))

open Classical in
noncomputable def bit (p : Prop) : Val := if p then .nil else .atom "false"

theorem bit_inj {p q : Prop} (h : bit p = bit q) : p = q := by
  apply propext
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b] at h ⊢

noncomputable def props : Coding Prop 0 bits where
  encode := bit
  injective := bit_inj
  valid := rfl
  full ρ z := by
    change z = Val.nil ∨ z = Val.atom "false" ↔ ∃ p : Prop, z = bit p
    constructor
    · rintro (rfl|rfl)
      · exact ⟨True,by simp [bit]⟩
      · exact ⟨False,by simp [bit]⟩
    · rintro ⟨p,rfl⟩; by_cases h : p <;> simp [bit,h]

def nats : Coding Nat 0 numbers where
  encode := Algebra.T.encode
  injective := Algebra.Vector.injective
  valid := rfl
  full := numbers_iff

def applyPrim (p : Algebra.Program) (x y : Term) :=
  fiber 0 (base (Upper.erase p.compile)) (.prod x y)

theorem prim_correct (ρ : Assignment) (p : Algebra.Program) (pure : p.compile.bare)
    {x y : Term} {n m : Nat}
    (l : eval ρ 0 x = one (nats.encode n)) (r : eval ρ 0 y = one (nats.encode m)) :
    eval ρ 0 (applyPrim p x y) = one (p.run (.cons (nats.encode n) (nats.encode m))) := by
  have e : eval ρ 0 (.prod x y) = one (node 0 (nats.encode n) (nats.encode m)) := by
    rw [eval_prod,l,r,product_one]
  funext z; apply propext
  rw [applyPrim,eval_fiber _ _ _ _ _ e,base_eval,T.den,Upper.erase_den _ _ pure,
    Algebra.Program.correct]
  rfl

theorem addition (ρ : Assignment) {x y : Term} {n m : Nat}
    (l : eval ρ 0 x = one (nats.encode n)) (r : eval ρ 0 y = one (nats.encode m)) :
    eval ρ 0 (applyPrim .add x y) = one (nats.encode (n + m)) := by
  rw [prim_correct ρ _ (by decide +kernel) l r]
  exact congrArg one (Algebra.Program.run_add n m)

theorem multiplication (ρ : Assignment) {x y : Term} {n m : Nat}
    (l : eval ρ 0 x = one (nats.encode n)) (r : eval ρ 0 y = one (nats.encode m)) :
    eval ρ 0 (applyPrim .mul x y) = one (nats.encode (n * m)) := by
  rw [prim_correct ρ _ (by decide +kernel) l r]
  exact congrArg one (Algebra.Program.run_mul n m)

theorem numeral_succ (ρ : Assignment) {x : Term} {n : Nat}
    (h : eval ρ 0 x = one (nats.encode n)) :
    eval ρ 0 (.prod truth x) = one (nats.encode (n+1)) := by
  rw [eval_prod,h,eval_truth,product_one]; rfl

theorem decide_iff (ρ : Assignment) {t : Term} {p : Prop} (h : holds ρ t ↔ p) :
    eval ρ 0 (decideP t) = one (props.encode p) := by
  funext v; apply propext
  rw [decideP,eval_join,eval_select,eval_select,holds_not,h]
  change (p ∧ v = Val.nil ∨ ¬p ∧ v = Val.atom "false") ↔ v = bit p
  by_cases k : p <;> simp [k,bit]

theorem read_iff (ρ : Assignment) {t : Term} {p : Prop}
    (h : eval ρ 0 t = one (props.encode p)) : holds ρ (read t) ↔ p := by
  rw [read,holds_inc,h,one_le]
  change bit p = Val.nil ↔ p
  by_cases k : p <;> simp [k,bit]

variable {Γ : Scope} {x y p : Term}

theorem valid_prim {q : Algebra.Program} (h : q.compile.scopedAt 0)
    (l : x.valid Γ 0) (r : y.valid Γ 0) : (applyPrim q x y).valid Γ 0 :=
  valid_fiber (valid_append (base_valid (Upper.erase_scope h)) Γ)
    (Bool.and_eq_true_iff.mpr ⟨l,r⟩)

theorem valid_read (h : x.valid Γ 0) : (read x).valid Γ 0 := valid_inc h rfl

theorem valid_decide (h : p.valid Γ 0) : (decideP p).valid Γ 0 :=
  Bool.and_eq_true_iff.mpr ⟨valid_select h rfl,
    valid_select (Bool.and_eq_true_iff.mpr ⟨rfl,h⟩) rfl⟩

end ProofSTT.Foundation.Hierarchy.Higher
