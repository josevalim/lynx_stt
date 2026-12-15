import ProofSTT.Foundation.Omega.Reduction.Scope
import ProofSTT.Foundation.Omega.Strict

/-!
Boxes can be eliminated from validity problems and from numerical
definitions. Eliminating them from the denotation of an arbitrary
type, including its values at abstract labels, has an exact criterion.
-/
namespace ProofSTT.Foundation.Omega.Reduction
open Term Ty

def context (ρ : Env) (L E : Subset) : Env := push E (push L ρ)

theorem body_adjust {L E : Subset} (ρ : Env) (t : Term) {p} (k : Symmetry p)
    (m : ∀ A, pull p (boxFor (levels L) (row E) A) = boxes (pull p A)) :
    pull p (eval (context ρ L E) (body t)) = eval (adjust p ρ) t := by
  rw [body,transport k _ (ρ := context ρ L E) (l := .var 1) (e := .var 0) (.inr m),context,adjust_up,adjust_up]

theorem standard_body (ρ : Env) (t : Term) : eval (context ρ spec namesTable) (body t) =
    eval ρ t := by
  have k : Symmetry id := ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
  exact body_adjust ρ t k (L := spec) (E := namesTable) (by
    intro A; rw [standard_levels,standard_rows,standard_box]; rfl)

theorem witness_iff (ρ L E) :
    holds (context ρ L E) witness ↔ Tower (levels L) (row E) := structure_iff ..

theorem hide_iff (ρ t x) : eval ρ (hide t) x ↔ ∃ L E,
    Tower (levels L) (row E) ∧ eval (context ρ L E) (body t) x := by
  simp only [hide,eval_ex,eval_select]
  exact exists_congr fun L => exists_congr fun E => and_congr_left' (witness_iff ρ L E)

theorem included (ρ t) : eval ρ t ⊑ eval ρ (hide t) := by
  intro x h
  exact (hide_iff ..).mpr ⟨spec,namesTable,by rw [standard_levels,standard_rows]; exact standard,
    by rwa [standard_body]⟩

def Equivariant (t : Term) := ∀ p, Symmetry p → ∀ ρ,
  pull p (eval ρ t) = eval (adjust p ρ) t

theorem hide_exact {t : Term} (h : Equivariant t) (ρ : Env) : eval ρ (hide t) = eval ρ t := by
  refine Ty.ext ?_ (included ρ t)
  intro x m
  obtain ⟨L,E,k,u⟩ := (hide_iff ..).mp m
  obtain ⟨y,rfl⟩ := k.onto x
  have e := body_adjust ρ t k.symmetry (L := L) (E := E) k.representation
  rw [← h _ k.symmetry] at e
  exact (congrFun e y).mp u

theorem expressible_iff {t : Term} {n} (s : t.valid n) :
    (∃ d : Term, d.valid n ∧ plain d ∧ ∀ ρ, eval ρ d = eval ρ t) ↔ Equivariant t := by
  constructor
  · rintro ⟨d,_,k,m⟩ p u ρ
    rw [← m,← m]; exact symmetry u ρ k
  · exact fun h => ⟨hide t,valid_hide s,plain_hide t,hide_exact h⟩

theorem runtime_iff {ρ t} (s : valid 0 t) (v : Val) :
    eval ρ (hide t) (runtime v) ↔ eval ρ t (runtime v) := by
  refine ⟨?_,included ρ t _⟩
  intro h
  obtain ⟨L,E,k,m⟩ := (hide_iff ..).mp h
  have u := body_adjust ρ t k.symmetry (L := L) (E := E) k.representation
  rw [Term.closed s _ ρ] at u
  exact (congrFun u _).mp (by rwa [pull,k.permute_runtime])

theorem query_iff (a b) : (∀ ρ, holds ρ (query a b)) ↔ ∀ ρ, eval ρ a ⊑ eval ρ b := by
  simp only [query,holds_type,holds_imp,holds_inc]
  constructor
  · intro h ρ
    have e : eval (context ρ spec namesTable) (body a) ⊑
        eval (context ρ spec namesTable) (body b) := h ρ _ _ (standard_holds ρ)
    rwa [standard_body,standard_body] at e
  · intro h ρ L E u
    have k := (witness_iff ρ L E).mp u
    change eval (context ρ L E) (body a) ⊑ eval (context ρ L E) (body b)
    rw [← k.symmetry.sub,body_adjust _ _ k.symmetry k.representation,
      body_adjust _ _ k.symmetry k.representation]
    exact h _

theorem validity (a b : Term) :
    (∀ ρ, eval ρ truth ⊑ eval ρ (query a b)) ↔ ∀ ρ, eval ρ a ⊑ eval ρ b := by
  simp only [eval_truth,Hierarchy.one_le]; exact query_iff a b

theorem numerical (P : Ty Nat) :
    Defines P ↔ ∃ t : Term, t.valid 0 ∧ plain t ∧
      ∀ m, eval emptyEnv t (runtime (Algebra.T.encode m)) ↔ P m := by
  constructor
  · rintro ⟨t,s,h⟩
    exact ⟨hide t,valid_hide s,plain_hide _,fun m => (runtime_iff s _).trans (h m)⟩
  · rintro ⟨t,s,_,h⟩; exact ⟨t,s,h⟩

theorem strict :
    ∃ t : Term, t.valid 0 ∧ plain t ∧ ∀ p : Hierarchy.Higher.Reverse.Unary,
      ¬∀ n, Hierarchy.Higher.Reverse.test p n ↔ eval emptyEnv t (runtime (Algebra.T.encode n)) := by
  obtain ⟨t,s,h,k⟩ := (numerical Omega.witness).mp beyond_ranks.1
  exact ⟨t,s,h,fun p c => beyond_finite_types p (fun n => (c n).trans (k n))⟩

end ProofSTT.Foundation.Omega.Reduction
