import ProofSTT.Foundation.Universe.Check.Strata
import ProofSTT.Foundation.Universe.Local

/-!
Rules for quoting and unquoting inclusions. Every theorem about the
interpreter needs evidence of a strict size step. No proof obligation
is discharged by consulting the semantic truth set. Scope is checked
before quotation, including before expanding unary variable indices.
-/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Strata

inductive Reflection where
  | runtime (d : Term) (a : T)
  | read (d t : Term)
  | test (d a b : Term)
  | quote (d a b : Term)
  | unquote (d a b : Term)
  | direct (d : Term) (a b : T)
  deriving Repr

namespace Reflection

def query (d a b : Term) :=
  inc (.lit (Limit.code (inc a b))) (Truth.reflects d)

def statement (d a b : Term) := inc (model d a) (model d b)

def ready : Reflection → Bool
  | .runtime _ _ => true
  | .read _ t => valid 0 t
  | .test _ a b | .quote _ a b | .unquote _ a b => valid 0 a && valid 0 b
  | .direct _ a b => a.scopedAt 0 && b.scopedAt 0

def title : Reflection → Term
  | .runtime d a => eqv (model d (Program.base a)) (Program.base a)
  | .read d t => eqv (Truth.interpret d (.lit (Limit.code t))) (model d t)
  | .test d a b => equivalent (query d a b) (statement d a b)
  | .quote d a b => query d a b
  | .unquote d a b => statement d a b
  | .direct d a b => query d (Program.base a) (Program.base b)

def facts : Reflection → List Term
  | .runtime d _ => [stratum d]
  | .read d _ | .test d _ _ => [stratum d,small d]
  | .quote d a b => [stratum d,small d,statement d a b]
  | .unquote d a b => [stratum d,small d,query d a b]
  | .direct d a b => [stratum d,small d,inc (Program.base a) (Program.base b)]

def step (r : Reflection) (g : Omega.Check.Goal) :=
  if r.ready then claim g r.title (r.facts.map (fact g.depth g.ctx)) else none

variable {ρ : Env.{u}} {a b d : Term}

theorem interpreter (c : holds ρ (stratum d)) (m : holds ρ (small d)) (s : valid 0 a) :
    eval ρ (Truth.interpret d (.lit (Limit.code a))) = eval ρ (model d a) := by
  have h : Truth.Step (eval ρ d) codes :=
    ⟨holds_stratum.mp c,outer_hereditary,inU_codes.mpr ((holds_small ..).mp m)⟩
  have k : within (domain codes) ρ d = eval ρ d := by rw [outer,within_all]
  have z := Truth.interpret_code h k a (a := .lit (Limit.code a)) rfl
  rw [outer,within_all,Relative.closed s emptyEnv ρ] at z
  rwa [eval_model]

theorem corresponds (c : holds ρ (stratum d)) (m : holds ρ (small d))
    (p : valid 0 a) (q : valid 0 b) :
    holds ρ (query d a b) ↔ holds ρ (statement d a b) := by
  have h : Truth.Step (eval ρ d) codes :=
    ⟨holds_stratum.mp c,outer_hereditary,inU_codes.mpr ((holds_small ..).mp m)⟩
  have k : within (domain codes) ρ d = eval ρ d := by rw [outer,within_all]
  have z := Truth.reflects_subtyping h k p q
  rw [outer,within_all] at z
  rw [query,holds_inc,eval_lit,one_le,z,statement,holds_inc,eval_model,eval_model]
  exact ⟨fun g => g ρ,fun g σ => by rw [Relative.closed p σ ρ,Relative.closed q σ ρ]; exact g⟩

theorem sound (r : Reflection) (g : Omega.Check.Goal) (h : Solved.{u} (r.step g)) :
    Valid.{u} g := by
  unfold step at h
  split at h <;> try contradiction
  rename_i ok
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,facts,List.map,ready,Bool.and_eq_true] at k ok ⊢
  case runtime =>
    rw [holds_eqv,eval_model,Truth.program (holds_stratum.mp (Valid.fact ((solved_one ..).mp k) e))]
  case read =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_eqv ..).mpr (interpreter (p.fact e) (q.fact e) ok)
  case test =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact holds_equivalent.mpr (corresponds (p.fact e) (q.fact e) ok.1 ok.2)
  case quote =>
    obtain ⟨p,q,t⟩ := (solved_three ..).mp k
    exact (corresponds (p.fact e) (q.fact e) ok.1 ok.2).mpr (t.fact e)
  case unquote =>
    obtain ⟨p,q,t⟩ := (solved_three ..).mp k
    exact (corresponds (p.fact e) (q.fact e) ok.1 ok.2).mp (t.fact e)
  case direct =>
    obtain ⟨p,q,t⟩ := (solved_three ..).mp k
    apply (corresponds (p.fact e) (q.fact e)
      (Program.base_valid ok.1) (Program.base_valid ok.2)).mpr
    have c := holds_stratum.mp (p.fact e)
    rw [statement,holds_inc,eval_model,eval_model,Truth.program c,Truth.program c]
    exact (holds_inc ..).mp (t.fact e)

end Reflection
end ProofSTT.Foundation.Universe.Check
