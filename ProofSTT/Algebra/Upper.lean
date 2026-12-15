import ProofSTT.Algebra.Upper.Rules
import ProofSTT.Algebra.Scope

/-!
Semantic upper bound for the single-domain calculus. Arithmetization uses
only 0, successor, +, ×, equality, membership, implication, falsity and
quantification over numbers and sets of numbers. Theorems at the end pair
this result with the converse compilation in Arithmetic.lean.

These are reductions of truth to validity and vice versa. A reduction of
truth does not yield an effective enumeration of all the valid judgments.
-/
namespace ProofSTT.Algebra.Upper
open Arithmetic Ty

def pull (σ : Sets) : Model := fun i v => σ i (value v)
def extendSet (A : SetV) : Ty Nat := fun n => ∃ v, n = value v ∧ A v

theorem extend_iff (A : SetV) (v : Val) : extendSet A (value v) ↔ A v := by
  simp [extendSet]

theorem pull_extend (σ : Sets) (A : SetV) :
    pull (push (extendSet A) σ) = push A (pull σ) := by
  funext i v
  cases i with
  | zero => exact propext (extend_iff _ _)
  | succ => rfl

theorem pull_push (σ : Sets) (B : Ty Nat) :
    pull (push B σ) = push (fun v => B (value v)) (pull σ) := by
  funext i
  cases i <;> rfl

/-- The guarded model requires either a closure or a list recursor.
We already know the number is a valid value code, so its tag suffices. -/
def functionTag (i : Nat) : F :=
  existsN (.imp (neg (.eq (nv (i+1)) (key 3 (nv 0))))
    (.eq (nv (i+1)) (key 4 (nv 0))))

theorem functionTag_iff (ν : Numbers) (σ : Sets) (i : Nat) (v : Val) (h : ν i = value v) :
    (functionTag i).holds ν σ ↔ callable v := by
  simp only [functionTag,existsN_iff,neg,Formula.holds,key_val,nv,Num.value,push,h]
  cases v <;> simp [value,callable]

def gate (tagged : Bool) (i : Nat) (p : F) : F :=
  if tagged then conj (functionTag i) p else p

def op (tagged : Bool) : SetV → SetV → SetV :=
  if tagged then ProofSTT.arr else contract

theorem gate_iff (ν : Numbers) (σ : Sets) (i : Nat) (v : Val) (h : ν i = value v)
    (tagged : Bool) (p : F) (A B : SetV)
    (k : p.holds ν σ ↔ contract A B v) :
    (gate tagged i p).holds ν σ ↔ op tagged A B v := by
  cases tagged
  · exact k
  · exact (conj_iff ..).trans (and_congr (functionTag_iff ν σ i v h) k)

/-- Number variable i codes the observation at which to test membership.
Type variables go straight to set variables. -/
def membership (tagged : Bool) : T → Nat → F
  | .bot, _ => .falsum
  | .nil, i => .eq (nv i) nilV
  | .atom a, i => .eq (nv i) (key 0 (lit (string a)))
  | .lam b, i => .eq (nv i) (key 3 (tuple (lit (expr b)) (key 0 .zero)))
  | .var j, i => .mem (nv i) j
  | .neg a, i => neg (membership tagged a i)
  | .join a b, i => .imp (neg (membership tagged a i)) (membership tagged b i)
  | .meet a b, i => conj (membership tagged a i) (membership tagged b i)
  | .prod a b, i =>
    someV (someV (conj (.eq (nv (i+2)) (pairV (nv 1) (nv 0)))
      (conj (membership tagged a 1) (membership tagged b 0))))
  | .arr a b, i =>
    gate tagged i (qVal (.imp (membership tagged a 0)
      (someV (conj (terminates (nv (i+2)) (nv 1) (nv 0)) (membership tagged b 0)))))
  | .all b, i => .allSet (membership tagged b i)

theorem membership_iff (tagged : Bool) (t : T) (ν : Numbers) (σ : Sets) (i : Nat) (v : Val)
    (h : ν i = value v) :
    (membership tagged t i).holds ν σ ↔ T.eval (op tagged) (pull σ) t v := by
  induction t generalizing ν σ i v with
  | bot => rfl
  | nil =>
    rw [membership,Formula.holds,nilV,key_val,Num.value]
    exact (iff_of_eq (congrArg (· = value Val.nil) h)).trans (value_eq ..)
  | atom a =>
    rw [membership,Formula.holds,key_val,lit_val]
    exact (iff_of_eq (congrArg (· = value (Val.atom a)) h)).trans (value_eq ..)
  | lam b =>
    rw [membership,Formula.holds,key_val,tuple_val,lit_val,key_val,Num.value]
    exact (iff_of_eq (congrArg (· = value (Val.closure b [])) h)).trans (value_eq ..)
  | var j =>
    change σ j (ν i) ↔ σ j (value v)
    rw [h]
  | neg a ha =>
    exact not_congr (ha ν σ i v h)
  | join a b ha hb =>
    rw [membership,neg,Formula.holds,Formula.holds,Formula.holds,ha ν σ i v h,
      hb ν σ i v h,T.eval]
    unfold Ty.join
    constructor
    · intro p
      by_cases k : T.eval (op tagged) (pull σ) a v
      · exact .inl k
      · exact .inr (p k)
    · exact fun p n => p.resolve_left n
  | meet a b ha hb =>
    rw [membership,conj_iff,ha ν σ i v h,hb ν σ i v h]
    rfl
  | prod a b ha hb =>
    have u (x y : Val) :
        (Formula.eq (nv (i+2)) (pairV (nv 1) (nv 0))).holds
          (push (value y) (push (value x) ν)) σ ↔ v = .cons x y := by
      rw [Formula.holds,pairV,key_val,tuple_val]
      change ν i = value (.cons x y) ↔ _
      rw [h,value_eq]
    rw [membership,someV_iff]
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨y,e⟩ := (someV_iff ..).mp k
      rw [conj_iff,u,conj_iff,ha _ _ _ x rfl,hb _ _ _ y rfl] at e
      rw [e.1]
      exact e.2
    · intro p
      cases v <;> try contradiction
      rename_i x y
      refine ⟨x,(someV_iff ..).mpr ⟨y,?_⟩⟩
      rw [conj_iff,u,conj_iff,ha _ _ _ x rfl,hb _ _ _ y rfl]
      exact ⟨rfl,p⟩
  | arr a b ha hb =>
    rw [membership,T.eval]
    apply gate_iff ν σ i v h
    rw [qVal_iff]
    apply forall_congr'
    intro x
    rw [Formula.holds,ha _ _ _ x rfl,someV_iff]
    apply imp_congr_right
    intro _
    apply exists_congr
    intro y
    rw [conj_iff,terminates_iff (push (value y) (push (value x) ν)) σ
      (f := nv (i+2)) (a := nv 1) (y := nv 0) (g := v) (x := x) (v := y) h rfl rfl,hb _ _ _ y rfl]
    rfl
  | all b ih =>
    rw [membership,Formula.holds,T.eval]
    constructor
    · intro k A
      rw [← pull_extend]
      exact (ih _ _ _ _ h).mp (k _)
    · intro k B
      apply (ih _ _ _ _ h).mpr
      rw [pull_push]
      exact k _

def query (tagged : Bool) (a b : T) : F := qVal (.imp (membership tagged a 0) (membership tagged b 0))

theorem query_iff (tagged : Bool) (a b : T) (ν : Numbers) (σ : Sets) :
    (query tagged a b).holds ν σ ↔ T.eval (op tagged) (pull σ) a ⊑ T.eval (op tagged) (pull σ) b := by
  rw [query,qVal_iff]
  apply forall_congr'
  intro v
  rw [Formula.holds,membership_iff _ _ _ _ _ v rfl,membership_iff _ _ _ _ _ v rfl]

theorem open_iff (tagged : Bool) (a b : T) (ν : Numbers) :
    (∀ σ, (query tagged a b).holds ν σ) ↔ ∀ ρ, T.eval (op tagged) ρ a ⊑ T.eval (op tagged) ρ b := by
  constructor
  · intro h ρ
    have e : pull (fun i => extendSet (ρ i)) = ρ := by
      funext i v
      exact propext (extend_iff _ _)
    have k := (query_iff ..).mp (h (fun i => extendSet (ρ i)))
    rwa [e] at k
  · exact fun h σ => (query_iff ..).mpr (h _)

def TrueInNat (p : Formula) := p.holds (fun _ => 0) (fun _ => empty)
def ValidInclusion (a b : T) := ∀ ρ, a.den ρ ⊑ b.den ρ

theorem upper (tagged : Bool) {a b : T} (ha : a.scopedAt 0) (hb : b.scopedAt 0) :
    TrueInNat (query tagged a b) ↔ ∀ ρ, T.eval (op tagged) ρ a ⊑ T.eval (op tagged) ρ b := by
  unfold TrueInNat
  rw [query_iff]
  constructor
  · intro h ρ
    have w : ∀ i, i < 0 → ρ i = pull (fun _ => empty) i := by intros; omega
    rw [T.closed_eval ha w,T.closed_eval hb w]
    exact h
  · exact fun h => h _

theorem lower (p : Formula) :
    T.top.scopedAt 0 ∧ (translate p).scopedAt 0 ∧
      (TrueInNat p ↔ ValidInclusion T.top (translate p)) :=
  ⟨rfl,Arithmetic.closed p,
    ⟨fun h ρ => (reduction p ρ).mpr h,fun h => (reduction p _).mp (h (fun _ => empty))⟩⟩

theorem round_trip (p : Formula) :
    TrueInNat (query false T.top (translate p)) ↔ TrueInNat p :=
  (upper false (lower p).1 (lower p).2.1).trans (lower p).2.2.symm

end ProofSTT.Algebra.Upper

namespace ProofSTT.Algebra.Upper
open Arithmetic Ty

def guardedTarget (p : Formula) : T := Guarded.checkAt T.top (translate p)

theorem guarded_lower (p : Formula) :
    Guarded.observer.scopedAt 0 ∧ (guardedTarget p).scopedAt 0 ∧
    (TrueInNat p ↔ ∀ ρ, Guarded.G Guarded.observer ρ ⊑ Guarded.G (guardedTarget p) ρ) :=
  ⟨rfl,Guarded.checkAt_scope (lower p).1 (lower p).2.1,
    ⟨fun h ρ => (guarded_reduction p ρ).mpr h,
     fun h => (guarded_reduction p _).mp (h (fun _ => empty))⟩⟩

theorem guarded_round_trip (p : Formula) :
    TrueInNat (query true Guarded.observer (guardedTarget p)) ↔ TrueInNat p :=
  (upper true (guarded_lower p).1 (guarded_lower p).2.1).trans (guarded_lower p).2.2.symm

end ProofSTT.Algebra.Upper
