import ProofSTT.Foundation.Coinduction
import ProofSTT.Foundation.Extensional
import ProofSTT.Foundation.ProgramProof

/-! The context rule connects two algebraic goals. A candidate relation
is submitted as a witness to an ordinary existential over types. Its
entire post-fixed-point condition is then a proof obligation. -/
namespace ProofSTT.Foundation.D
open T Behavior
variable {Γ : Context} {x y a b r : T}

def fromSimulation (p : D Γ truth (single x)) (q : D Γ truth (single y))
    (h : D Γ (.prod x y) simulation) : D Γ (.arr y .bot) (.arr x .bot) :=
  three (.call .context) p q h rfl

def toSimulation (p : D Γ truth (single x)) (q : D Γ truth (single y))
    (h : D Γ (.arr y .bot) (.arr x .bot)) : D Γ (.prod x y) simulation :=
  three (.call .context) p q h (by simp [Rule.step,Call.step])

def approx (p : D Γ truth (single x)) (q : D Γ truth (single y))
    (m : D Γ (.prod x y) r) (s : D Γ r (body.inst r)) : D Γ truth (approximates x y) :=
  (fromSimulation p q (m.trans (coinduct body r s))).reflect

def successStep (i : D Γ truth (single x)) (j : D Γ truth (single y))
    (k : D Γ truth (single a)) (p : D Γ x (.total a b)) (q : D Γ y (.total a r)) :
    D Γ truth (action (.prod b r) x a y a) := by
  let l := result i k p
  let m := result j k q
  exact (squashIntro (paired l.projectL m.projectL)
    ((refl _).both (prod l.projectR.read m.projectR.read))).inr.inr

def nonemptyClosure (e : Expr) (σ : Env) (p : T) : D Γ truth (imp (inc (.lam e σ) .nil) p) :=
  introH (empty (literal _) (contradiction ((hyp 0).read) (apart (by intro h; cases h))))

set_option maxRecDepth 8192 in
def cyclicStep {e d : Expr} {σ τ : Env}
    (p : D (extend Γ top) (.lam e σ) (.total (.var 0) (.lam e σ)))
    (q : D (extend Γ top) (.lam d τ) (.total (.var 0) (.lam d τ))) :
    D Γ (.prod (.lam e σ) (.lam d τ)) (body.inst (.prod (.lam e σ) (.lam d τ))) := by
  apply unionR _ (literal (.closure e σ)) (greatest _)
  apply unionR _ (literal (.closure d τ)) (greatest _)
  apply whenIntro
  apply both (both (nonemptyClosure e σ _) (nonemptyClosure d τ _))
  apply both
  · exact (both (fails 1 head (.closure d τ) rfl).inl (fails 1 tail (.closure d τ) rfl).inl).inr
  · exact universal (successStep (literal _) (literal _) (fresh _ _) p q)

end ProofSTT.Foundation.D
