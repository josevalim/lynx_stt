import ProofSTT.Foundation.Universe.Reduction.Scope
import ProofSTT.Foundation.Universe.Limit.Strict

/-!
Preserve all validity problems and all closed runtime observations.
Uniform equivalence of arbitrary open types has a precise condition
in terms of changes of the abstract names.
-/
namespace ProofSTT.Foundation.Universe.Reduction
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Reduction (plain base)
universe u

theorem body_adjust {E : Subset.{u}} (ρ : Env.{u}) (t : Term) {p} (k : Symmetry p)
    (m : ∀ A, pull p (label (fiber E) A) = boxes (pull p A)) :
    pull p (eval (push E ρ) (body t)) = eval (adjust p ρ) t := by
  rw [body,transport k _ (ρ := push E ρ) (e := .var 0) (.inr m),adjust_up]

theorem standard_body (ρ : Env.{u}) (t : Term) : eval (push standardTable ρ) (body t) =
    eval ρ t := by
  have k : Symmetry.{u} id := ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
  exact body_adjust ρ t k (E := standardTable) (by intro A; rw [standard_rows,standard_label]; rfl)

theorem hide_iff (ρ : Env.{u}) (t x) : eval ρ (hide t) x ↔ ∃ E,
    Frame (fiber E) ∧ eval (push E ρ) (body t) x := by
  simp only [hide,eval_ex,eval_select,witness_iff]

theorem included (ρ : Env.{u}) (t) : eval ρ t ⊑ eval ρ (hide t) := by
  intro x h
  exact (hide_iff ..).mpr ⟨_,(witness_iff ..).mp (witness_standard ρ),by rwa [standard_body]⟩

def Equivariant (t : Term) := ∀ (p : Endo.{u}), Symmetry p → ∀ ρ,
  pull p (eval ρ t) = eval (adjust p ρ) t

theorem hide_exact {t : Term} (h : Equivariant.{u} t) (ρ : Env.{u}) :
    eval ρ (hide t) = eval ρ t := by
  refine Ty.ext ?_ (included ρ t)
  intro x m
  obtain ⟨E,k,r⟩ := (hide_iff ..).mp m
  obtain ⟨y,rfl⟩ := k.onto x
  have e := body_adjust ρ t k.symmetry (E := E) k.representation
  rw [← h _ k.symmetry] at e
  exact (congrFun e y).mp r

theorem expressible_iff {t : Term} {n} (s : t.valid n) :
    (∃ d : Term, d.valid n ∧ plain d ∧ ∀ ρ : Env.{u}, eval ρ d = eval ρ t) ↔
      Equivariant.{u} t := by
  constructor
  · rintro ⟨d,_,k,m⟩ p u ρ
    rw [← m,← m]; exact symmetry u ρ k
  · exact fun h => ⟨hide t,valid_hide s,plain_hide t,hide_exact h⟩

theorem runtime_iff {ρ : Env.{u}} {t} (s : valid 0 t) (v : Val) :
    eval ρ (hide t) (runtime v) ↔ eval ρ t (runtime v) := by
  refine ⟨?_,included ρ t _⟩
  intro h
  obtain ⟨E,k,m⟩ := (hide_iff ..).mp h
  have d := body_adjust ρ t k.symmetry (E := E) k.representation
  rw [closed s _ ρ] at d
  exact (congrFun d _).mp (by rwa [pull,k.runtime])

theorem query_iff (a b) :
    (∀ ρ : Env.{u}, holds ρ (query a b)) ↔ ∀ ρ : Env.{u}, eval ρ a ⊑ eval ρ b := by
  simp only [query,holds_type,holds_imp,holds_inc]
  constructor
  · intro h ρ
    have e : eval (push standardTable ρ) (body a) ⊑
        eval (push standardTable ρ) (body b) := h ρ _ (witness_standard ρ)
    rwa [standard_body,standard_body] at e
  · intro h ρ E m
    have k := (witness_iff ρ E).mp m
    rw [← k.symmetry.sub,body_adjust _ _ k.symmetry k.representation,
      body_adjust _ _ k.symmetry k.representation]
    exact h _

theorem validity (a b : Term) :
    (∀ ρ : Env.{u}, eval ρ truth ⊑ eval ρ (query a b)) ↔
    ∀ ρ : Env.{u}, eval ρ a ⊑ eval ρ b := by
  simp only [eval_truth,one_le]; exact query_iff a b

theorem numerical (P : Ty Nat) :
    Limit.Defines.{u} P ↔ ∃ t : Term, t.valid 0 ∧ plain t ∧
      ∀ m, eval emptyEnv.{u} t (num m) ↔ P m := by
  constructor
  · rintro ⟨t,s,h⟩
    exact ⟨hide t,valid_hide s,plain_hide _,fun m => (runtime_iff s _).trans (h m)⟩
  · rintro ⟨t,s,_,h⟩; exact ⟨t,s,h⟩

theorem strict :
    ∃ t : Term, t.valid 0 ∧ plain t ∧
      (∀ m, eval emptyEnv.{u} t (num m) ↔ Limit.witness m) ∧ ¬Omega.Defines Limit.witness := by
  obtain ⟨t,s,h,k⟩ := (numerical.{u} _).mp Limit.strict.1
  exact ⟨t,s,h,k,Limit.strict.{u}.2⟩

end ProofSTT.Foundation.Universe.Reduction
