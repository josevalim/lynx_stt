import ProofSTT.Foundation.LegacyBinding
import ProofSTT.Foundation.DependentProof
import ProofSTT.Algebra.Dependent.Soundness
import ProofSTT.Algebra.Incompleteness

/-!
Earlier certificates can be imported as lemmas. Every import is checked
by the original verifier and translated structurally. The receiver
supplies no asserted type, assumptions or truth flag for an import.
-/
namespace ProofSTT.Foundation
open Ty

structure Bundle where
  prior : List Algebra.Certificate
  main : Certificate
  deriving Repr

namespace Bundle

def context (prior : List Algebra.Certificate) : Context :=
  prior.map fun c => (Legacy.embed c.lhs, Legacy.embed c.rhs)

def check (b : Bundle) : Bool :=
  b.prior.all Algebra.Certificate.check && b.main.under (context b.prior)

theorem sound {b : Bundle} (h : b.check) (ρ : Model) :
    b.main.lhs.den ρ ⊑ b.main.rhs.den ρ := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at h
  apply Certificate.valid h.2 ρ
  intro c m
  obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
  exact (Legacy.inclusion ..).mpr (Algebra.Certificate.sound (h.1 p k) ρ)

def transfer (c : Algebra.Certificate) : Bundle :=
  ⟨[c],⟨Legacy.embed c.lhs,Legacy.embed c.rhs,[.order (.hyp 0)]⟩⟩

theorem transfer_iff (c : Algebra.Certificate) : (transfer c).check ↔ c.check := by
  constructor
  · intro h
    exact (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) c (List.mem_singleton_self _)
  · intro h
    have sc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1)
    have l := Legacy.embed_scoped sc.1
    have r := Legacy.embed_scoped sc.2
    simp [transfer,check,h,Certificate.under,context,l,r,replay,Rule.step,Order.step]

theorem consistent {b : Bundle} (h : b.check) (e : b.main.lhs = T.truth)
    (k : b.main.rhs = .bot) : False := by
  have m := sound h (fun _ => empty)
  rw [e,k] at m; exact m .nil rfl

end Bundle

namespace Legacy
open Algebra.Dependent

variable (ρ : Model) (x a b : Old)

theorem typed (v : Val) :
    (embed (Algebra.Dependent.typed x a)).den ρ v ↔
      T.holds ordinary ρ (T.typed (embed x) (embed a)) := by
  rw [den_embed,T.typed_iff]
  change _ ↔ ∃ w, (embed x).den ρ = one w ∧ (embed a).den ρ w
  simp only [den_embed]
  exact typed_iff Algebra.runtime ..

theorem identity : (embed (ident a b)).den ρ = (T.eqv (embed a) (embed b)).den ρ := by
  funext v; apply propext
  rw [den_embed,ident_iff,T.den,T.eval_eqv]
  rw [← T.den,← T.den,den_embed,den_embed]

theorem dependentPair :
    (embed (sum a b)).den ρ = (T.sigma (embed a) (.prod (embed b) .nil)).den ρ :=
  sigma ρ a (.prod b .nil)

variable {s : Scope} {e : Term} {a : Old} {ρ : Model} {σ : Env}

theorem accepted (d : Typing s e a) : (Bundle.transfer d.certificate).check :=
  (Bundle.transfer_iff _).mpr d.accepted

theorem preserves (d : Typing s e a) (h : Assignment s ρ σ) :
    ∃ v, (embed (s.name e)).den ρ = one v ∧
      Execution.Ends (.eval σ e.erase) (.ok v) ∧ (embed a).den ρ v := by
  simp only [den_embed,Execution.success]
  exact d.exact_result h

theorem typed_at (d : Typing s e a) (h : Assignment s ρ σ) :
    T.holds ordinary ρ (T.typed (embed (s.name e)) (embed a)) := by
  obtain ⟨v,u,_,m⟩ := preserves d h
  exact (T.typed_iff ..).mpr ⟨v,u,m⟩

theorem lambda {b : Old} (d : Typing s (.lam e) (a.pi b)) (h : Assignment s ρ σ) :
    (T.pi (embed a) (embed b)).den ρ (.closure e.erase σ) := by
  rw [← pi,den_embed]
  exact ⟨trivial,d.preserves h ⟨1,rfl⟩⟩

end Legacy

namespace Separation
open Algebra.Limits

/-- An inclusion the earlier checker could not prove, with its exact
translation. Specializing the intersection at δ would demand a success
on δ. The two-edge cycle refutes that demand. -/
def impossibleBefore : D [] (Legacy.embed delta) (Legacy.embed avoidsSelf) := by
  let d := T.lit Execution.delta
  have k : D [] d (.arr d .bot) := D.read (D.cycle 1 0 2 _ _ Execution.delta_check)
  have w : D [] d (.iUnion d (.arr (.var 0) .bot)) :=
    D.unionR (.arr (.var 0) .bot) (D.literal _) (D.refl _) k
  apply D.disjoint
  exact D.interL (.total (.var 0) T.top.up) (D.literal _) (D.refl _) (D.right w.neg)

theorem strictly_more : impossibleBefore.certificate.check ∧
    ∀ rs, Algebra.Certificate.check ⟨delta,avoidsSelf,rs⟩ = false :=
  ⟨impossibleBefore.checked (by decide) (by decide),no_loop_script⟩

end Separation
end ProofSTT.Foundation
