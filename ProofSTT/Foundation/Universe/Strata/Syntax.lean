import ProofSTT.Foundation.Universe.Strata.Lifting
import ProofSTT.Foundation.Universe.Numbers

/-!
Priority of layers is expressed by naming. Heredity, the domain
and well-founded induction over all layers are object formulas.
-/
namespace ProofSTT.Foundation.Universe.Strata
open Ty
open Omega (Term)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
universe u

variable {ρ : Env.{u}} {a b d p j : Term}

def domainTy (d : Term) := collect (named d.up (.var 0))
def stratum (d : Term) :=
  let v := domainTy d
  Term.meet (closedTy d) (.meet
    (inc (.meet v (.prod top top)) (.prod v v))
    (inc (.meet v names) d))

def nextTy (d : Term) := leastTy (.join d (.box d))

theorem eval_domain : eval ρ (domainTy d) = domain (eval ρ d) := by
  funext x; simp only [domainTy,eval_collect,holds_named,eval_up,eval_var,push,domain]

theorem holds_stratum : holds ρ (stratum d) ↔ Hereditary (eval ρ d) := by
  simp only [stratum,holds_both,holds_closed,holds_inc,eval_meet,eval_names,
    eval_prod,eval_domain,eval_top]
  constructor
  · rintro ⟨c,p,r⟩
    exact ⟨c,fun h => at_node.mp (p _ ⟨h,at_node.mpr ⟨trivial,trivial⟩⟩),
      fun h m => r _ ⟨h,m⟩⟩
  · intro c
    refine ⟨c.toClosed,?_,fun _ h => c.recognize h.1 h.2⟩
    rintro _ ⟨t,_,_,rfl,_⟩; exact at_node.mpr (c.unpack t)

theorem eval_next : eval ρ (nextTy d) = successor (eval ρ d) := by
  rw [nextTy,eval_least,eval_join,eval_box,successor]

/-- The body p is open in the current universe at index zero.
The use of under preserves the other free variables in the
induction hypothesis. -/
def progressive (p : Term) := everyType (imp (stratum (.var 0))
  (imp (everyType (imp (.meet (stratum (.var 0)) (named (.var 1) (.var 0))) p.under)) p))
def throughout (p : Term) := everyType (imp (stratum (.var 0)) p)

theorem holds_throughout : holds ρ (throughout p) ↔
    ∀ U, Hereditary U → holds (push U ρ) p := by
  simp only [throughout,holds_type,holds_imp,holds_stratum,eval_var,push]

theorem holds_progressive : holds ρ (progressive p) ↔
    ∀ U, Hereditary U → (∀ V, Hereditary V → InU U V → holds (push V ρ) p) →
      holds (push U ρ) p := by
  have t (U V) : holds (push V (push U ρ)) p.under ↔ holds (push V ρ) p := by
    rw [holds,eval_under,holds]
  simp only [progressive,holds_type,holds_imp,holds_both,holds_named,holds_stratum,
    eval_var,push,t,and_imp]

theorem induction_rule (h : holds ρ (progressive p)) : holds ρ (throughout p) :=
  holds_throughout.mpr (induction (P := fun U => holds (push U ρ) p)
    (holds_progressive.mp h))

end ProofSTT.Foundation.Universe.Strata
