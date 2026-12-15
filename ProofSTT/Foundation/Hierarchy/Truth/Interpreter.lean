import ProofSTT.Foundation.Hierarchy.Truth.Syntax

/-!
One uniform evaluator in the next rank. Quantification over the
interpretation table is semantic and gives no checker instruction.
The diagonal test distinguishes definability from mere cardinality.
-/
namespace ProofSTT.Foundation.Hierarchy
open Ty Term

/-- Bounds the input ranks of binders. For a well-sorted closed term
whose result level is also bounded, this bounds every intermediate rank. -/
def Term.bounded (limit : Nat) : Term → Bool
  | .neg t | .box t => t.bounded limit
  | .join a b | .meet a b | .prod a b | .arr a b => a.bounded limit && b.bounded limit
  | .all j b => j ≤ limit && b.bounded limit
  | .iUnion j a b => j ≤ limit && a.bounded limit && b.bounded limit
  | _ => true

theorem Term.base_bounded (t : T) (n : Nat) : (base t).bounded n := by
  induction t <;> simp [base,bounded, *]

namespace Truth

def interpret (c : Term) :=
  ex 1 (select (equations (.var 0)) (fetch (.var 0) init c.up))
def self := collect 0 (inc 0 (.var 0) (interpret (.var 0)))
def reflects := collect 0 (inc 0 truth (interpret (.var 0)))

theorem valid_self : self.valid [] 0 := by decide +kernel
theorem valid_reflects : reflects.valid [] 0 := by decide +kernel
theorem bounded_self : self.bounded 1 := by decide +kernel
theorem bounded_reflects : reflects.bounded 1 := by decide +kernel

variable (ρ : Assignment)

theorem interpret_code (t : T) {c : Term} (hc : eval ρ 0 c = one (code t)) :
    eval ρ 0 (interpret c) = t.den (fun _ => empty) := by
  funext v; apply propext
  have eq (R : Relation) (u : Correct R) :
      eval (add R ρ) 0 (fetch (.var 0) init c.up) = t.den (fun _ => empty) := by
    rw [eval_fetch,eval_var,add_here,eval_up,hc]
    change query R (one initial) (one (code t)) = _
    rw [query_one]
    exact (u.agrees [] t).trans (by rw [environment,lookup_initial])
  simp only [interpret,eval_ex,eval_select,equations_iff,eval_var,add_here]
  constructor
  · rintro ⟨R,k,m⟩
    rwa [eq R k] at m
  · exact fun h => ⟨semantic,exists_correct,by rw [eq semantic exists_correct]; exact h⟩

theorem self_iff (t : T) :
    eval ρ 0 self (code t) ↔ t.den (fun _ => empty) (code t) := by
  rw [self,eval_collect,holds_inc,interpret_code _ t (by simp),eval_var,add_here,one_le]

theorem reflects_iff (t : T) :
    eval ρ 0 reflects (code t) ↔ T.holds ordinary (fun _ => empty) t := by
  rw [reflects,eval_collect,holds_inc,interpret_code _ t (by simp),eval_truth,one_le]; rfl

/-- No rank-zero set expression gives this membership test, even just
on codes of closed terms. Evaluation of the candidate uses no parameters. -/
theorem no_self (d : T) (h : d.scopedAt 0) :
    ¬∀ t : T, t.scopedAt 0 → (d.den (fun _ => empty) (code t) ↔ eval ρ 0 self (code t)) := by
  intro k
  let t := T.neg d
  have e := (k t h).trans (self_iff ρ t)
  change _ ↔ ¬d.den (fun _ => empty) (code t) at e
  exact (fun n => n (e.mpr n)) fun p => e.mp p p

theorem strict (d : T) : eval ρ 0 self ≠ d.den (fun _ => empty) := by
  intro k
  have e := self_iff ρ (.neg d)
  rw [k] at e
  change _ ↔ ¬d.den (fun _ => empty) (code (.neg d)) at e
  exact (fun n => n (e.mpr n)) fun p => e.mp p p

/-- The extra rank internalizes the *truth condition* for any closed
level-zero subtyping question. -/
def includes (a b : T) := code (T.inc a b)
theorem reflects_subtyping (a b : T) (ha : a.scopedAt 0) (hb : b.scopedAt 0) :
    eval ρ 0 reflects (includes a b) ↔ ∀ σ, a.den σ ⊑ b.den σ := by
  rw [includes,reflects_iff,T.holds_inc]
  refine ⟨fun h σ => ?_,fun h => h _⟩
  rw [T.den,T.den,T.closed_eval ha (σ := fun _ => empty) (by simp),
    T.closed_eval hb (σ := fun _ => empty) (by simp)]
  exact h

end Truth
end ProofSTT.Foundation.Hierarchy
