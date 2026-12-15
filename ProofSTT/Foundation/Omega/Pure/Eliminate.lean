import ProofSTT.Foundation.Omega.Pure.Translate

/-!
Numerical definitions and universally valid inclusions survive the
removal of boxes, arrows and all literals except []. This does not
synthesize proofs of the translated claims or identify runtime closures
with numerical data in the original model.
-/
namespace ProofSTT.Foundation.Omega.Pure
open Term Ty Reduction

def mask (n i : Nat) := if i < n then Term.meet space (.var i) else .bot
def decodeInputs (ρ : Env) : Env := fun i z => ρ i (code z)
def result (n : Nat) (t : Term) := read ((translate t).bind (mask n))

theorem unmask (ρ) : decodeInputs (inputs ρ) = ρ := by
  funext i z; exact propext (code_frame.at_image ..)

theorem result_valid {t n} (s : valid n t) : ClosedAt n (result n t) := by
  apply check_valid _ _ ClosedAt.empty
  apply ClosedAt.subst (translate_valid s)
  intro i
  by_cases k : i < n
  · rw [mask,ite_eq_left k]; exact universe_closed.both (ClosedAt.var k)
  · rw [mask,ite_eq_right k]; exact ClosedAt.empty

theorem mask_eq {i n} (m : i < n) (ρ : Env) :
    eval ρ (mask n i) = inputs (decodeInputs ρ) i := by
  rw [mask,ite_eq_left m,eval_meet,eval_universe,eval_var]
  exact image_eq (fun _ k => k.1) (fun _ => and_iff_right (code_frame.into _))

theorem result_iff {t n} (s : valid n t) (p : plain t) (ρ m) :
    eval ρ (result n t) (num m) ↔ eval (decodeInputs ρ) t (num m) := by
  have u := scope_eq (translate_valid s).1 (fun _ k => mask_eq k ρ)
  rw [result,read_iff,eval_bind,u,translate_eval p,← code_runtime,code_frame.at_image,
    num,Hierarchy.Higher.same_numeral]

def query (n a b) := result n (Reduction.query a b)

theorem query_valid {n a b} (s : valid n a) (k : valid n b) :
    ClosedAt n (query n a b) := result_valid (Reduction.valid_query s k)

theorem validity {n a b} (s : valid n a) (k : valid n b) :
    (∀ ρ, eval ρ truth ⊑ eval ρ (query n a b)) ↔ ∀ ρ, eval ρ a ⊑ eval ρ b := by
  rw [← Reduction.query_iff a b]
  have at_nil (ρ) : eval ρ truth ⊑ eval ρ (query n a b) ↔
      holds (decodeInputs ρ) (Reduction.query a b) := by
    rw [eval_truth,Hierarchy.one_le]
    exact result_iff (Reduction.valid_query s k) (Reduction.plain_query ..) ρ 0
  constructor
  · intro h ρ; simpa only [unmask] using (at_nil _).mp (h (inputs ρ))
  · exact fun h ρ => (at_nil _).mpr (h _)

def project (t) := result 0 (hide t)

theorem project_valid {t} (s : valid 0 t) : ClosedAt 0 (project t) :=
  result_valid (valid_hide s)

theorem project_iff {t} (s : valid 0 t) (ρ m) :
    eval ρ (project t) (runtime (Algebra.T.encode m)) ↔
    eval ρ t (runtime (Algebra.T.encode m)) := by
  have h := result_iff (valid_hide s) (plain_hide _) ρ m
  rw [num,Hierarchy.Higher.same_numeral,runtime_iff s,Term.closed s _ ρ] at h
  exact h

theorem numerical (P : Ty Nat) :
    Defines P ↔ ∃ t : Term, t.valid 0 ∧ data t ∧
      ∀ m, eval emptyEnv t (runtime (Algebra.T.encode m)) ↔ P m := by
  constructor
  · rintro ⟨t,s,h⟩
    exact ⟨project t,(project_valid s).1,(project_valid s).2,
      fun m => (project_iff s _ _).trans (h m)⟩
  · rintro ⟨t,s,_,h⟩; exact ⟨t,s,h⟩

theorem strict :
    ∃ t : Term, t.valid 0 ∧ data t ∧ ∀ p : Hierarchy.Higher.Reverse.Unary,
      ¬∀ n, Hierarchy.Higher.Reverse.test p n ↔ eval emptyEnv t (runtime (Algebra.T.encode n)) := by
  obtain ⟨t,s,h,k⟩ := (numerical Omega.witness).mp beyond_ranks.1
  exact ⟨t,s,h,fun p c => beyond_finite_types p (fun n => (c n).trans (k n))⟩

end ProofSTT.Foundation.Omega.Pure
