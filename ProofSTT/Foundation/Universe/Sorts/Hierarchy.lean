import ProofSTT.Foundation.Universe.Check.Data
import ProofSTT.Foundation.Universe.Check.Header

/-! A cumulative hierarchy with an impredicative bottom sort.
Numbers index finite object-language expressions. The sort at zero
is the powerset of the existing truth singleton. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

/-- Sort 0 codes propositions. Sort (i+1) codes types in Uᵢ. -/
def sort : Nat → Term
  | 0 => powerTy truth
  | i+1 => inner i

/-- Naming a type in a sort requires an actual singleton code. -/
def hasSort (a : Term) (i : Nat) := named (sort i) a
def proof (p : Term) := inc p truth

theorem sort_valid (n i) : (sort i).valid n := by
  cases i with
  | zero => exact Omega.Term.weaken (n := 0) rfl (Nat.zero_le _)
  | succ i => exact Omega.Term.weaken (inner_valid _) (Nat.zero_le _)

theorem at_zero (ρ : Env.{u}) (p : Term) :
    holds ρ (hasSort p 0) ↔ eval ρ p ⊑ one (runtime .nil) := by
  rw [hasSort,sort,holds_named,eval_power,eval_truth]
  constructor
  · rintro ⟨x,m,k⟩
    exact (contents_eq m) ▸ (power_iff.mp k).2
  · intro h
    have d := (IsSmall.point _).sub h
    exact ⟨_,d.witness,_,h,d.witness⟩

theorem proof_iff (ρ : Env.{u}) (p : Term) :
    holds ρ (proof p) ↔ holds ρ (hasSort p 0) := (holds_inc ..).trans (at_zero ..).symm

theorem at_type (ρ : Env.{u}) (a : Term) (i) :
    holds ρ (hasSort a (i+1)) ↔ InU (stage i) (eval ρ a) := by
  rw [hasSort,sort,holds_named,eval_inner]

theorem as_term (ρ : Env.{u}) (a d : Term) :
    holds ρ (typed (.box a) d) ↔ holds ρ (named d a) := by
  rw [holds_typed,holds_named,eval_box]
  exact ⟨by rintro ⟨x,k,h⟩; exact ⟨x,(congrFun k x).mpr rfl,h⟩,
    by rintro ⟨_,k,h⟩; exact ⟨_,boxed k,h⟩⟩

theorem small_of (h : holds ρ (hasSort a i)) : IsSmall (eval ρ a) :=
  ((holds_named ..).mp h).small

theorem truth_in (c : Closed U) : InU U (one (runtime .nil)) :=
  c.point c.base ⟨.nil,trivial,rfl⟩

theorem prop_in (c : Closed U) : InU U (eval ρ (sort 0)) := by
  rw [sort,eval_power,eval_truth]
  exact c.pow (truth_in c)

theorem sub (ρ : Env.{u}) (h : i ≤ j) : eval ρ (sort i) ⊑ eval ρ (sort j) := by
  cases j with
  | zero =>
    have e := Nat.eq_zero_of_le_zero h
    rw [e]; exact Ty.refl _
  | succ j =>
    cases i with
    | zero =>
      rw [sort,sort,eval_inner,eval_power,eval_truth]
      exact (stage_closed j).lower (truth_in (stage_closed j))
    | succ i =>
      rw [sort,sort,eval_inner,eval_inner]
      exact cumulative (Nat.le_of_succ_le_succ h)

theorem lift (p : holds ρ (hasSort a i)) (h : i ≤ j) : holds ρ (hasSort a j) :=
  (holds_named ..).mpr (((holds_named ..).mp p).mono (sub ρ h))

theorem codes_only (ρ : Env.{u}) (i) : eval ρ (sort i) ⊑ codes := by
  cases i with
  | zero =>
    rw [sort,eval_power]
    exact fun _ h => (power_iff.mp h).1
  | succ i =>
    rw [sort,eval_inner]
    exact (stage_closed i).names

theorem small_iff (ρ : Env.{u}) (i) : IsSmall (eval ρ (sort i)) ↔ Supports.{u} i := by
  cases i with
  | zero => exact ⟨fun _ => ground,fun _ => (prop_in codes_closed).small⟩
  | succ i =>
    rw [sort,eval_inner]
    exact supports_iff.symm

/-- Exact universe condition, including level zero and exhausted hosts. -/
theorem formation (ρ : Env.{u}) (i j) :
    holds ρ (hasSort (sort i) j) ↔ i < j ∧ Supports.{u} i := by
  constructor
  · intro h
    obtain ⟨x,p,m⟩ := (holds_named ..).mp h
    refine ⟨?_,(small_iff ρ i).mp (box_small p)⟩
    exact Nat.lt_of_not_ge (fun e => no_containment p (sub ρ e _ m))
  · rintro ⟨u,h⟩
    apply lift _ u
    cases i with
    | zero => exact (at_type ..).mpr (prop_in (stage_closed _))
    | succ i =>
      rw [at_type,sort,eval_inner]
      exact stage_in (supports_iff.mp h)

theorem decode (h : holds ρ (typed x (sort i))) : holds ρ (hasSort (readSet x) i) := by
  obtain ⟨v,p,m⟩ := holds_typed.mp h
  rw [hasSort,holds_named,read_one _ p]
  exact ⟨_,box_contents (codes_only ρ i _ m),m⟩

theorem decode_name (h : holds ρ (hasSort a i)) : eval ρ (readSet (.box a)) = eval ρ a :=
  read_box _ _ (small_of h)

theorem name_decode (h : holds ρ (typed x (sort i))) : eval ρ (.box (readSet x)) = eval ρ x := by
  obtain ⟨v,p,m⟩ := holds_typed.mp h
  rw [eval_box,read_one _ p,p]
  exact boxed (box_contents (codes_only ρ i _ m))

end ProofSTT.Foundation.Universe.Sorts
