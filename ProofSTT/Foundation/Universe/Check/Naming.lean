import ProofSTT.Foundation.Universe.Check.Claim

/-! Formation of a universe, its universal property, safe coding and
decoding, and the two size obstructions. -/
namespace ProofSTT.Foundation.Universe.Check
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

inductive Naming where
  | outer
  | least (seed : Term)
  | contains (seed : Term)
  | bound (seed domain : Term)
  | large
  | noAll
  | outside (a : Term)
  | intro (domain a : Term)
  | read (domain x : Term)
  | smallOf (domain a : Term)
  | asCode (a : Term)
  | decode (a : Term)
  | encode (x : Term)
  | move (domain target a : Term)
  | classified (domain : Term)
  | grow (domain : Term)
  | next (domain : Term)
  deriving Repr

namespace Naming

def title : Naming → Term
  | .outer => closedTy names
  | .least s => closedTy (leastTy s)
  | .contains s => inc s (leastTy s)
  | .bound s d => inc (leastTy s) d
  | .large => notP (small top)
  | .noAll => notP (small names)
  | .outside a => inc (.box a) (.neg a)
  | .intro d a => typed (.box a) d
  | .read d x => named d (readSet x)
  | .smallOf _ a => small a
  | .asCode a => named names a
  | .decode a => eqv (readSet (.box a)) a
  | .encode x => eqv (.box (readSet x)) x
  | .move _ d a => named d a
  | .classified d => inc d names
  | .grow d => closedTy (leastTy (.join d (.box d)))
  | .next d => named (leastTy (.join d (.box d))) d

def need : Naming → List Term
  | .outer | .contains _ | .large | .noAll | .outside _ => []
  | .least s => [inc s names]
  | .bound s d => [closedTy d,inc s d]
  | .intro d a | .smallOf d a => [named d a]
  | .read d x => [closedTy d,typed x d]
  | .asCode a | .decode a => [small a]
  | .encode x => [typed x names]
  | .move d e a => [inc d e,named d a]
  | .classified d | .grow d => [closedTy d]
  | .next d => [small d]

def step (r : Naming) (g : Goal) :=
  claim g r.title (r.need.map (fact g.depth g.ctx))

theorem sound (r : Naming) (g : Goal) (h : Solved.{u} (r.step g)) : Valid.{u} g := by
  apply claim_sound h
  intro ρ e k
  cases r <;> simp only [title,need,List.map] at k ⊢
  case outer => rw [holds_closed,eval_names]; exact codes_closed
  case least =>
    rw [holds_closed,eval_least]
    have m := (holds_inc ..).mp (Valid.fact ((solved_one ..).mp k) e)
    rw [eval_names] at m; exact least_closed m
  case contains => rw [holds_inc,eval_least]; exact seed _
  case bound =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    rw [holds_inc,eval_least]
    exact least_le ((holds_closed ..).mp (p.fact e)) ((holds_inc ..).mp (q.fact e))
  case large => rw [holds_not,holds_small,eval_top]; exact top_large
  case noAll => rw [holds_not,holds_small,eval_names]; exact codes_large
  case outside =>
    rw [holds_inc,eval_box,eval_neg]; exact fun _ u => no_containment u
  case intro =>
    have t := (holds_named ..).mp (Valid.fact ((solved_one ..).mp k) e)
    exact holds_typed.mpr ⟨_,boxed t.small.witness,t.code⟩
  case read =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    obtain ⟨x,l,z⟩ := holds_typed.mp (q.fact e)
    rw [holds_named,read_one _ l]
    exact ((holds_closed ..).mp (p.fact e)).member z
  case smallOf =>
    exact (holds_small ..).mpr ((holds_named ..).mp (Valid.fact ((solved_one ..).mp k) e)).small
  case asCode =>
    rw [holds_named,eval_names,inU_codes,← holds_small]
    exact Valid.fact ((solved_one ..).mp k) e
  case decode =>
    exact (holds_eqv ..).mpr (read_box _ _ ((holds_small ..).mp (Valid.fact ((solved_one ..).mp k) e)))
  case encode =>
    obtain ⟨x,l,z⟩ := holds_typed.mp (Valid.fact ((solved_one ..).mp k) e)
    rw [eval_names] at z
    rw [holds_eqv,eval_box,read_one _ l,l]
    exact boxed (box_contents z)
  case move =>
    obtain ⟨p,q⟩ := (solved_two ..).mp k
    exact (holds_named ..).mpr (((holds_named ..).mp (q.fact e)).mono ((holds_inc ..).mp (p.fact e)))
  case classified =>
    rw [holds_inc,eval_names]
    exact ((holds_closed ..).mp (Valid.fact ((solved_one ..).mp k) e)).names
  case grow =>
    rw [holds_closed,eval_least,eval_join,eval_box]
    have d := (holds_closed ..).mp (Valid.fact ((solved_one ..).mp k) e)
    exact least_closed (fun _ m => m.elim (d.names _) (fun q => ⟨_,q⟩))
  case next =>
    rw [holds_named,eval_least,eval_join,eval_box]
    have d := (holds_small ..).mp (Valid.fact ((solved_one ..).mp k) e)
    exact ⟨_,d.witness,seed _ _ (.inr d.witness)⟩

end Naming
end ProofSTT.Foundation.Universe.Check
