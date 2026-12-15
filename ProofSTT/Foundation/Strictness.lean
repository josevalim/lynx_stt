import ProofSTT.Foundation.Probe

/-!
Sharpness of the locality obstruction. Strict domain and strict codomain
need only ordinary arrows and type quantification. The universal test
restricts attention to sets on which errors are already excluded. A
singleton containing any successful input is such a set.
-/
namespace ProofSTT.Foundation.Boundary
open T Ty Execution

def onSuccess (a b : T) : T :=
  let d := T.meet a.up (.var 0)
  .meet funs (.all (.join (.neg (.arr d top)) (.arr d b.up)))

def inputBound (a : T) := onSuccess (.neg a) .bot
def outputBound (b : T) := onSuccess top b

variable {a b : T}

theorem plain_up (h : plain a) : plain a.up := fragment_rename h _
theorem plain_success (h : plain a) (k : plain b) : plain (onSuccess a b) := by
  simp [plain,onSuccess,funs,top,fragment,plain_up h,plain_up k]

theorem plain_input (h : plain a) : plain (inputBound a) := plain_success h rfl
theorem plain_output (h : plain b) : plain (outputBound b) := plain_success rfl h

theorem scope_success {n} (h : a.scopedAt n) (k : b.scopedAt n) :
    (onSuccess a b).scopedAt n := by
  simp [onSuccess,funs,top,scopedAt,scoped_up h,scoped_up k]

variable (ρ : Model) (a b : T) (f : Val)

theorem test_at :
    (onSuccess a b).den ρ f ↔ callable f ∧
      ∀ X : VTy, ordinary (a.den ρ ⋒ X) any f → ordinary (a.den ρ ⋒ X) (b.den ρ) f := by
  have e := den_funs ρ
  unfold den at e
  simp only [den,onSuccess,eval_meet,e,eval_all,eval_join,eval_neg]
  simp only [eval,eval_up,eval_top,push]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro X
  constructor
  · exact fun h k => h.resolve_left (fun n => n k)
  · intro h
    exact (Classical.em _).imp_left h |>.symm

theorem onSuccess_iff :
    (onSuccess a b).den ρ f ↔ callable f ∧
      ∀ x, a.den ρ x → ∀ y, (Cmd.call f x).Runs y → b.den ρ y := by
  rw [test_at]
  apply and_congr_right
  intro c
  constructor
  · intro h x m y r
    have e : ordinary (a.den ρ ⋒ one x) any f := by
      refine ⟨c,?_⟩
      rintro _ ⟨_,rfl⟩
      exact ⟨success_no_error r,fun _ _ => trivial⟩
    exact ((h (one x) e).2 x ⟨m,rfl⟩).2 y r
  · exact fun h _ d => ⟨c,fun x k => ⟨(d.2 x k).1,h x k.1⟩⟩

theorem input_eq : (inputBound a).den ρ = a.strictDomain.den ρ := by
  funext f; apply propext
  rw [inputBound,onSuccess_iff,strictDomain_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro h x ⟨y,r⟩
    exact Classical.byContradiction fun n => h x n y r
  · exact fun h x n y r => (n (h x ⟨y,r⟩)).elim

theorem output_eq : (outputBound b).den ρ = b.strictCodomain.den ρ := by
  funext f; apply propext
  rw [outputBound,onSuccess_iff,strictCodomain_iff]
  apply and_congr_right
  intro _
  exact ⟨by rintro h y ⟨x,r⟩; exact h x (fun p => p) y r,
    fun h x _ y r => h y ⟨x,r⟩⟩

theorem success_eq :
    (T.meet (.arr a b) (inputBound a)).den ρ = (success a b).den ρ :=
  congrArg (fun s => ordinary (a.den ρ) (b.den ρ) ⋒ s) (input_eq ..)

theorem strong_eq :
    (T.meet (.arr a b) (outputBound b)).den ρ = (strong a b).den ρ :=
  congrArg (fun s => ordinary (a.den ρ) (b.den ρ) ⋒ s) (output_eq ..)

end ProofSTT.Foundation.Boundary
