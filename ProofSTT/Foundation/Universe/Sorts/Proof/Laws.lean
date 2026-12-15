import ProofSTT.Foundation.Universe.Sorts.Proof.Truncation

/-! Generators for quantified laws, including unbounded quantification. -/
namespace ProofSTT.Foundation.Universe
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u
open Check (levels declarations)
open Omega.Term (valid_up valid_inst)

variable {n m k i j : Nat} {Γ Δ Θ Λ : Omega.Check.Context} {a b c d x y t f g p q r : Term}
open Sorts (sort hasSort productAt lambdaAt applyAt motiveAt)
open Sequent

namespace Sorts.Laws

def X := Term.var 0
def Y := Term.var 1
def Z := Term.var 2

def idProp := every (sort 0) (every (readSet X) (readSet Y))

/-- Π P : Prop. P → P. The value in the conclusion does not reveal
the evidence, which includes the decoding of the quantified name. -/
def idProof (s : Scoped n Γ) : Fact n Γ (typed truth idProp) := by
  let v := fresh s (sort_valid n 0)
  rw [sort_up] at v
  let w := fresh v.ctx (a := readSet X) v.nameOf.body
  have p : Fact (n+2) _ (typed Y (sort 0)) := term (hyp w.ctx 2) (hyp w.ctx 3)
  exact fromProof (universal (universal (truthOf p.nameOf.ofProp w)))

def reflexive (a : Term) := every a (identity X X)
def reflexivity (s : Scoped n Γ) (u : a.valid n) : Fact n Γ (typed truth (reflexive a)) :=
  let v := fresh s u
  fromProof (universal (idIntro v.fst).sub)

def irrelevantProp := every (sort 0) (every (readSet X) (every (readSet Y) (identity Y X)))

def irrelProof (s : Scoped n Γ) : Fact n Γ (typed truth irrelevantProp) := by
  let v := fresh s (sort_valid n 0)
  let w := fresh v.ctx (a := readSet X) (by simp [X,valid])
  let z := fresh w.ctx (a := readSet Y) (by simp [Y,valid])
  have p : Fact (n+3) _ (typed Z (sort 0)) := term (hyp z.ctx 4) (hyp z.ctx 5)
  let cutProof := p.nameOf.ofProp
  let ctx := z.ctx.cons cutProof.src cutProof.dst
  apply fromProof
  apply universal
  apply universal
  apply universal
  apply cut cutProof
  have q : Fact (n+3) _ (typed Y (readSet Z)) := term (hyp ctx 3) (hyp ctx 4)
  have k : Fact (n+3) _ (typed X (readSet Z)) := term (hyp ctx 1) (hyp ctx 2)
  let e := Sequent.irrelevant (hyp ctx 0) q k
  exact squashIntro (term q.fst ((refl ctx q.sub.src).both e.fst.read))

/-- The β result contains a free variable before instantiation.
The input proof supplies the smallness evidence. -/
def idBeta (h : Fact n Γ (hasSort a i)) (u : Fact n Γ (typed x a)) :
    Fact n Γ (eqv (applyAt i (lambdaAt i a X) x) x) := by
  apply cut (h.both u)
  let w := fresh (h.ctx.cons h.src (h.both u).dst) h.body
  have boths : Fact (n+1) _ (.meet (hasSort a i).up (typed x a).up) := hyp w.ctx 2
  have t : Fact (n+1) _ (named (sort i).up a.up) := boths.fst
  rw [sort_up] at t
  let k := hyp (h.ctx.cons h.src (h.both u).dst) 0
  exact Sequent.beta (j := i) (fun _ => k.fst.smallOf) t w k.snd

def truthSort (s : Scoped n Γ) : Fact n Γ (hasSort truth 0) := (Sequent.refl s rfl).proposition
def point (s : Scoped n Γ) : Fact n Γ (typed truth truth) := (Sequent.refl s rfl).fromProof

def oneData (s : Scoped n Γ) : Fact n Γ (hasSort truth 1) :=
  namedLit (Sequent.closed s 0) (Scope.valid_inner 0 _) .nil

def recoverOne (s : Scoped n Γ) : Fact n Γ (typed (.iUnion truth X) truth) := by
  let v := fresh s (a := truth) rfl
  exact truncElim (b := truth) rfl (squashIntro (point s)).fromProof v
    (proofsCohere (refl v.ctx (a := truth) rfl) v)

end Sorts.Laws
end ProofSTT.Foundation.Universe
