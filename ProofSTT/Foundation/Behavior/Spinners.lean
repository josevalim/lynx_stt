import ProofSTT.Foundation.Behavior.Proof
import ProofSTT.Foundation.Thunks

/-! Each successful call returns a fresh copy of the calling closure.
The captures are different, so even the exact graphs disagree. The
two closures are observationally identical under arbitrary use. -/
namespace ProofSTT.Foundation.Behavior.Spinners
open T D
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def maker (σ : Env) := Val.closure (.lam Thunks.selfBody) σ
def spin (σ : Env) := Val.closure Thunks.selfBody (maker σ :: σ)
def plan (σ : Env) := Plan.app (.var 1) (.var 1) (.lit (spin σ))

def produces {Γ : Context} (σ : Env) (a : T) : D Γ (.lit (spin σ)) (.total a (.lit (spin σ))) :=
  program a (plan σ) (maker σ :: σ) (piTotal a (.lit (spin σ)))
    (.cons (D.returns 2 (maker σ) (maker σ) (spin σ) rfl).read .nil)

/-- A single pair as the entire candidate simulation. -/
def invariant (σ τ : Env) := T.prod (.lit (spin σ)) (.lit (spin τ))

def invariantProof (σ τ : Env) :
    D [] (invariant σ τ) (body.inst (invariant σ τ)) :=
  cyclicStep (produces σ _) (produces τ _)

def direction (σ τ : Env) : D [] (.arr (.lit (spin τ)) .bot) (.arr (.lit (spin σ)) .bot) :=
  fromSimulation (literal _) (literal _) (D.coinduct body _ (invariantProof σ τ))

def proof (σ τ : Env) : D [] truth (contextual (.lit (spin σ)) (.lit (spin τ))) :=
  reflectEq (direction σ τ) (direction τ σ)

def compare : D [] truth (.meet (notP (same (.lit (spin [])) (.lit (spin [.nil]))))
    (contextual (.lit (spin [])) (.lit (spin [.nil])))) :=
  (unequal (by decide)).both (proof _ _)

def roundTrip (σ τ : Env) : D [] (invariant σ τ) simulation :=
  toSimulation (literal _) (literal _) (direction σ τ)

theorem accepted : compare.certificate.check := compare.checked rfl rfl

theorem same_in_contexts (σ τ : Env) : Same (spin σ) (spin τ) :=
  (contextual_iff (ρ := fun _ => Ty.empty) (i := .lit (spin σ)) (j := .lit (spin τ))
    rfl rfl).mp ((proof σ τ).proves.valid _ (by simp [Satisfies]) .nil rfl)

theorem different_results (ρ : Model) {σ τ : Env} (p : σ ≠ τ) :
    ¬holds ordinary ρ (behavioral (.lit (spin σ)) (.lit (spin τ))) := by
  intro k
  have t := (behavioral_iff ρ (f := .lit (spin σ)) (g := .lit (spin τ))
    (F := spin σ) (G := spin τ) rfl rfl).mp k
  have u := (t.1 .nil (spin σ)).mp ⟨4,rfl⟩
  have h : spin σ = spin τ := Cmd.deterministic u ⟨4,rfl⟩
  exact p (List.cons.inj (Val.closure.inj h).2).2

def productive := T.total .nil (.var 0)
def stream := productive.nu

def infinite : D [] (.lit Thunks.spin) stream :=
  D.coinduct productive _ (produces [] .nil)

def force : D [] stream (.total .nil stream) := coUnroll productive

theorem outside_finite : ¬ Thunks.chain.den (fun _ => Ty.empty) Thunks.spin := by
  intro k
  have t := Thunks.total.proves.valid (fun _ => Ty.empty) (by simp [Satisfies]) _ rfl
  obtain ⟨_,h,_⟩ := ((total_iff ..).mp t).2 _ k
  have loop := Thunks.cyclic.proves.valid (fun _ => Ty.empty) (by simp [Satisfies]) _ rfl
  exact never ((T.diverges_iff _ (T.eval_lit ..) (T.eval_lit ..)).mp loop) ((Execution.success ..).mpr h)

end ProofSTT.Foundation.Behavior.Spinners
