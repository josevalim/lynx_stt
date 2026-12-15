import ProofSTT.Foundation.Hierarchy.Tarski.Power
import ProofSTT.Foundation.Hierarchy.Proof.Instantiation.Discharge

/-!
Parallel dependent substitution. Each entry supplies a term of its
declared type *after* substituting all the earlier entries. In the
compiled proof two corresponding claims per entry are discharged.
-/
namespace ProofSTT.Foundation.Hierarchy.Tarski
open Term

def E.compiled (σ : Nat → E) := fun n => (σ n).compile

theorem E.compiled_push (x : E) (σ : Nat → E) :
    compiled (push x σ) = push x.compile (compiled σ) := by
  funext n; cases n <;> rfl

inductive Env (Θ : Telescope) : Telescope → (Nat → E) → Type where
  | nil (w : Θ.Ok) : Env Θ .nil E.var
  | snoc {Γ σ i a x} (env : Env Θ Γ σ) (u : Has Θ i x (E.bind σ a)) :
      Env Θ (.snoc Γ i a) (push x σ)

namespace Env
variable {Γ Θ : Telescope} {σ : Nat → E}

theorem ok (e : Env Θ Γ σ) : Θ.Ok := by
  cases e with
  | nil w => exact w
  | snoc _ u => exact u.valid.1

theorem levels (e : Env Θ Γ σ) :
    ∀ n j, Γ.scope[n]? = some j → (E.compiled σ n).valid Θ.scope j := by
  induction e with
  | nil => simp [Telescope.scope]
  | snoc _ u ih =>
    intro n j hj
    cases n with
    | zero => cases Option.some.inj hj; exact u.valid.2.1
    | succ n => exact ih n j hj

def entries {Γ σ} (e : Env Θ Γ σ) :
    Instantiation.Evidence Θ.scope Θ.facts (E.compiled σ) Γ.facts :=
  match e with
  | .nil _ => .nil
  | @Env.snoc _ Γ σ i a x tail u => by
    rw [E.compiled_push]
    let d := u.compile
    unfold Evidence at d
    rw [E.compile_bind] at d
    refine .cons ?_ (.cons ?_ (tail.entries.extend x.compile))
    · rw [bind_single]
      exact d.projectL
    · rw [Term.up,bind_rename]
      exact d.projectR.read

end Env

namespace Has
variable {Γ Θ : Telescope} {σ : Nat → E} {i j : Nat} {t a d : E}

def weaken (u : Has Γ i t a) (s : Γ.Form j d) : Has (.snoc Γ j d) i t.up a.up := by
  refine ofEvidence ?_
  unfold Evidence
  rw [E.compile_up,E.compile_up]
  exact u.compile.weakenTerm s

def substitute (u : Has Γ i t a) (e : Env Θ Γ σ) : Has Θ i (t.bind σ) (a.bind σ) := by
  let r := u.compile.substitute e.ok e.levels e.entries
  refine ofEvidence ?_
  unfold Evidence
  rw [E.compile_bind,E.compile_bind]
  exact r.convert rfl (bind_typed ..)

def applySubst (u : Has Γ i t a) (e : Env Θ Γ σ) :
    Proof [] [] (Θ.close (typed i (t.bind σ).compile (a.bind σ).compile)) :=
  (u.substitute e).close

theorem subst_checked (u : Has Γ i t a) (e : Env Θ Γ σ) :
    (u.applySubst e).certificate.check := (u.applySubst e).accepted

end Has
end ProofSTT.Foundation.Hierarchy.Tarski
