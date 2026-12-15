import ProofSTT.Foundation.Omega.Interpreter
import ProofSTT.Foundation.Hierarchy.Rank.Numeric.Strict

/-!
Numerical separation at the limit. The diagonal is a closed expression
using the same finite grammar. The proof covers *all* lower definitions
of sets of numerals, with no bound fixed in advance on the input ranks.
-/
namespace ProofSTT.Foundation.Omega
open Term Ty
open Hierarchy (Assignment zero)
open Hierarchy.Truth (Serial)
open Hierarchy.Truth.Serialization (relation entry_iff)

def fromBase (a : T) := atRank 0 (Hierarchy.Term.base a)

theorem base_valid {t : T} (s : t.scopedAt 0) : (fromBase t).valid 0 :=
  valid_at (Hierarchy.Term.base_valid s)

theorem base_at (ρ : Env) (t : T) (x : Val) :
    eval ρ (fromBase t) (runtime x) ↔ t.den (Hierarchy.Term.ground (split ρ)) x := by
  rw [fromBase,eval_at,Hierarchy.Term.base_eval]
  exact (congrFun (slice_spread (i := 0) _) x).to_iff

def diagonal := refineBy numbers (.iUnion self
  (inc (.prod (.var 0) (.var 1)) (fromBase relation)))

theorem diagonal_valid : diagonal.valid 0 := by
  have s := weaken (base_valid Hierarchy.Truth.Serialization.closed) (show 0 ≤ 2 by decide)
  have k := weaken self_valid (show 0 ≤ 1 by decide)
  simp [diagonal,refineBy,select,inc,notP,squash,truth,diff,valid,numbers_valid,s,k]

theorem diagonal_iff (ρ : Env) {v : Val} {m : Nat} (h : Serial v m) :
    eval ρ diagonal (runtime (Algebra.T.encode m)) ↔ eval ρ self (runtime v) := by
  let σ := push (one (runtime (Algebra.T.encode m))) ρ
  have member : eval ρ numbers (runtime (Algebra.T.encode m)) :=
    (eval_numbers ..).mpr ⟨m,by rw [num,Hierarchy.Higher.same_numeral]⟩
  have eq (w : Val) : holds (push (one (runtime w)) σ)
      (inc (.prod (.var 0) (.var 1)) (fromBase relation)) ↔ Serial w m := by
    rw [holds_inc,eval_prod,eval_var,eval_var]
    change product (one (runtime w)) (one (runtime (Algebra.T.encode m))) ⊑ _ ↔ _
    rw [product_runtime,Hierarchy.one_le,base_at]
    exact entry_iff ..
  rw [diagonal,eval_refine,and_iff_right member,holds_some]
  change (∃ x, eval σ self x ∧ _) ↔ _
  rw [Term.closed self_valid σ ρ]
  constructor
  · rintro ⟨x,p,q⟩
    obtain ⟨w,rfl⟩ := (show carrier 0 x from by
      simpa only [region_eq] using ((eval_refine ..).mp p).1)
    exact (Serial.injective ((eq w).mp q) h) ▸ p
  · exact fun p => ⟨_,p,(eq v).mpr h⟩

open Hierarchy.Rank.Numeric (data serial numbers_data readSerial readSerial_valid
  readSerial_data readSerial_iff closed_iff)

theorem numerical_gap (ρ : Env) (σ : Assignment) {t : Hierarchy.Term} (s : t.valid [] 0) :
    ¬∀ m, eval ρ diagonal (runtime (Algebra.T.encode m)) ↔
      Hierarchy.Term.eval σ 0 t (Algebra.T.encode m) := by
  intro agree
  let d := Hierarchy.Term.neg (readSerial (Hierarchy.Rank.Numeric.numbers t))
  have ok : d.valid [] 0 := readSerial_valid (Hierarchy.Rank.Numeric.numbers_valid s)
  have p : data d := readSerial_data (numbers_data t)
  obtain ⟨m,h⟩ := serial p
  have wrong := (diagonal_iff ρ h).trans (self_iff ρ d)
  rw [Hierarchy.Term.closed ok zero σ] at wrong
  rw [show d = .neg (readSerial (Hierarchy.Rank.Numeric.numbers t)) from rfl,
    Hierarchy.Term.eval_neg,readSerial_iff _ _ h,closed_iff s] at wrong
  have e := (agree m).symm.trans wrong
  exact (fun u => u (e.mpr u)) (fun v => e.mp v v)

def Defines (P : Ty Nat) := ∃ t : Term, t.valid 0 ∧
  ∀ m, eval emptyEnv t (runtime (Algebra.T.encode m)) ↔ P m

def witness (m : Nat) := eval emptyEnv diagonal (runtime (Algebra.T.encode m))

theorem beyond_ranks :
    Defines witness ∧ ∀ n, ¬Hierarchy.Rank.Numeric.Defines n witness := by
  refine ⟨⟨diagonal,diagonal_valid,fun _ => Iff.rfl⟩,?_⟩
  rintro n ⟨t,s,_,e⟩
  exact numerical_gap emptyEnv zero s (fun m => (e m).symm)

open Hierarchy.Higher.Reverse (Unary test exact_finite_types)

theorem finite_types (P : Ty Nat) (h : ∃ p : Unary, ∀ n, test p n ↔ P n) : Defines P := by
  obtain ⟨t,s,c⟩ := (exact_finite_types P).mpr h
  refine ⟨atRank 0 t,valid_at s,fun n => ?_⟩
  rw [eval_at]
  exact (congrFun (slice_spread (i := 0) _) _).to_iff.trans (c n)

theorem beyond_finite_types (p : Unary) : ¬∀ n, test p n ↔ witness n := by
  intro h
  obtain ⟨t,q,r⟩ := (exact_finite_types witness).mpr ⟨p,h⟩
  exact numerical_gap emptyEnv zero q (fun n => (r n).symm)

end ProofSTT.Foundation.Omega
