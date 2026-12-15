import ProofSTT.Foundation.Hierarchy.Higher.Proof.Numerals
import ProofSTT.Foundation.Hierarchy.Proof.Comprehension

/-! Arithmetic induction for an arbitrary formula with free parameters.
The proof first derives membership in the comprehension, with the
predecessor and induction hypothesis both available in the step. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Peano
open Term Derivation

variable {Γ : Scope} {Δ : Context} {p : Term}

def invariant (p : Term) := Term.meet numbers (collect 0 p)
abbrev stepCtx (Δ : Context) (p : Term) := extend Δ 0 (invariant p)

theorem stepScope (w : Scoped Γ Δ) (h : p.valid (0::Γ) 0) : Scoped (0::Γ) (stepCtx Δ p) :=
  w.extend (valid_meet (numbersValid _) (valid_collect h))

def hypothesis (h : p.valid (0::Γ) 0) (w : Scoped (0::Γ) (stepCtx Δ p)) :
    Proof (0::Γ) (stepCtx Δ p) p :=
  (extract (valid_under h 0) (fresh w) (bound w).projectR).convert rfl (here p)

def closeBy (h : p.valid (0::Γ) 0) (u : Proof Γ Δ (p.inst truth))
    (v : Proof (0::Γ) (stepCtx Δ p) (p.under.inst (successor (.var 0)))) :
    Derivation Γ Δ 0 numbers (collect 0 p) :=
  let begin := collectR h (literal u.ctx .nil) u
  let next := collectR (valid_under h 0) (paired (literal v.ctx .nil) (fresh v.ctx)) v
  Derivation.induction (layerValid Γ) (casesOnJoin begin (unionL (c := collect 0 p) next)) rfl

def conclude (h : p.valid (0::Γ) 0) (d : Derivation Γ Δ 0 numbers (collect 0 p)) :
    Proof Γ Δ (every 0 numbers p) :=
  let w := (d.ctx.cons d.src d.dst).extend d.src
  let fact : Derivation _ _ 0 numbers.up (collect 0 p).up := hyp w 2
  let use := extract (valid_under h 0) (fresh w) ((bound w).trans fact)
  cut d (universal (use.convert rfl (here p)))

def step (p : Term) := every 0 numbers (imp p (p.under.inst (successor (.var 0))))

theorem valid_step (h : p.valid (0::Γ) 0) : (step p).valid Γ 0 :=
  valid_every (numbersValid _) (valid_join (valid_diff (a := truth) rfl h)
    (valid_inst (valid_under h 0) (valid_prod (a := truth) rfl (valid_here ..))))

def induction (h : p.valid (0::Γ) 0) (u : Proof Γ Δ (p.inst truth))
    (v : Proof Γ Δ (step p)) : Proof Γ Δ (every 0 numbers p) := by
  let fact := u.both v
  let w := fact.ctx.cons fact.src fact.dst
  let start : Proof _ _ (.meet (p.inst truth) (step p)) := hyp w 0
  let m := stepScope w h
  let both : Proof _ _ (.meet (p.inst truth).up (step p).up) := hyp m 2
  let call := specialize both.projectR (fresh m) (bound m).projectL
  let shift : (imp p (p.under.inst (successor (.var 0)))).under.inst (.var 0) =
      imp p (p.under.inst (successor (.var 0))) := here _
  let advance := (call.convert rfl shift).mp (hypothesis h m)
  exact cut fact (conclude h (closeBy h start.projectL advance))

end ProofSTT.Foundation.Hierarchy.Higher.Peano
