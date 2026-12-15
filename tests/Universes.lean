import ProofSTT.Foundation.Universe

/-! No execution oracle or universe syntax is supplied to the kernel. -/
namespace ProofSTT.Foundation.Universe.Tests
open Ty Check
open Omega (Term typed)
open Omega.Term (truth top single)

universe u

example (f : Obj.{u+1} → Obj.{u}) : ¬ Function.Injective f := strict f
example (A : Subset.{u}) (F : Subset.{u+1}) :
    boxes (higherSet A) ⊑ F ↔ F (boxUp A) := up_member
example (A B : Subset.{u}) (h : IsSmall A) : boxes A ⊑ boxes B ↔ A = B := box_equal h

-- A large set has no name. Mistaking two absent names for equality
-- of the underlying types would identify all objects with all codes.
example : boxes.{u} any = boxes codes := (unboxed top_large).trans (unboxed codes_large).symm
example : (any : Subset.{u}) ≠ codes := by
  intro e
  have t : codes.{u} (runtime .nil) := (congrFun e _).mp trivial
  obtain ⟨_,h⟩ := t; exact box_runtime h

example (ρ : Env.{u}) : holds ρ (single (.box .bot)) :=
  (holds_single ..).mpr ⟨_,boxed IsSmall.bot.witness⟩
example (ρ : Env.{u}) : ¬holds ρ (small names) := by
  rw [holds_small,eval_names]; exact codes_large
example (i) (ρ : Env.{u}) : holds ρ (closedTy (inner i)) := by
  rw [holds_closed,eval_inner]; exact stage_closed _
example (i) (ρ : Env.{u}) : holds ρ (small (inner i)) ↔ Supports.{u} (i+1) :=
  small_inner ρ i

example : Supports.{u+5} 5 := third.up.up
example : InU.{u+2} (stage 2) (stage 1) := stage_in (supports_iff.mp second)
example : ¬stage.{u+2} 2 ⊑ stage 1 :=
  stage_strict (supports_iff.mp second) (by decide)
example (h : Supports.{u} 6) : Supports.{u+1} 7 := h.up

example (A : Subset.{u}) (B : Obj.{u} → Subset.{u}) (h : IsSmall A) (f : Obj.{u}) :
    maps A B f ↔ ∃ s : Section A B, f = encode h s := full h f
example (d a : Subset.{u}) (b : Obj.{u} → Subset.{u}) (c : Closed d) (k : InU d a)
    (t : ∀ x, a x → InU d (b x)) :
    InU d (maps a b) ∧ InU d (sums a b) ∧ InU d (W.trees a b) :=
  ⟨c.pi k t,c.sigma k t,c.w k t⟩

example (ρ : Env.{u}) : eval ρ W.Fan.term ⊑ eval ρ W.Fan.tree := W.Fan.typed ρ
example (ρ : Env.{u}) (n) : ¬eval ρ W.Fan.term ⊑ W.Fan.approx n := W.Fan.escapes ρ n
example (ρ : Env.{u}) : eval ρ W.Fan.left = one (num 1) := W.Fan.computed ρ
example (ρ : Env.{u}) (n) : W.Fan.count ρ (W.Fan.finite n) = one (num n) :=
  W.Fan.finite_depth ρ n
example (a b s : Term) (ρ : Env.{u}) :
    MonotoneAt ρ (wLayer a b) ∧ MonotoneAt ρ (recLayer a b s) :=
  ⟨w_mono ρ a b,rec_mono ρ a b s⟩

example (a b : Term) : (∀ ρ : Env.{u}, eval ρ (Limit.translate a) ⊑ eval ρ (Limit.translate b)) ↔
    ∀ σ, Term.eval σ a ⊑ Term.eval σ b := Limit.inclusion ..
example (a b : Term) (ρ : Env.{u}) (s : a.valid 0) (t : b.valid 0) :
    eval ρ Limit.reflects (runtime (Limit.code (Term.inc a b))) ↔
      ∀ σ, Term.eval σ a ⊑ Term.eval σ b := Limit.reflects_subtyping ρ s t
example : Limit.Defines.{u} Limit.witness ∧ ¬Omega.Defines Limit.witness := Limit.strict

example (c : Omega.Certificate) :
    (Certificate.quote c).check ↔ (Certificate.direct c).check :=
  (Certificate.quote_iff _).trans (Certificate.direct_iff _).symm
example (rs) : Certificate.check ⟨[],truth,.bot,rs⟩ = false := Certificate.consistent (us := []) ground.{0} rs
example (rs) : Certificate.check ⟨Check.levels 3,truth,.bot,rs⟩ = false :=
  Certificate.consistent (us := levels 3) third.{0} rs

example : Certificate.check ⟨[names],truth,small names,[.order (.hyp 0)]⟩ = false := by decide
example : Certificate.check ⟨[inner 1],truth,small (inner 1),[.order (.hyp 0)]⟩ = false := by
  decide +kernel
example : Certificate.check ⟨[],top,names,[.derived .unbox,.order .top,.order .refl]⟩ = false := by
  decide +kernel

open ProofSTT.Foundation.Universe.Examples
example (ρ : Env.{u+1}) : holds ρ (typed polyFn polyType) :=
  Certificate.sound (c := polyId) (by decide +kernel) ρ first (runtime .nil) rfl

example (ρ : Env.{u+1}) : InU (stage 1) (eval ρ polyType) := by
  have h : holds ρ (named (inner 1) polyType) :=
    Certificate.sound (c := polyFormation) (by decide +kernel) ρ first (runtime .nil) rfl
  rw [holds_named,eval_inner] at h; exact h

section Reduction

example (a : Term) (ρ : Env.{u}) : holds ρ (Size.intrinsic a) ↔ holds ρ (small a) := by
  rw [Size.holds_intrinsic,holds_small]

example (a b : Term) : (∀ ρ : Env.{u}, eval ρ truth ⊑ eval ρ (Reduction.query a b)) ↔
    ∀ ρ : Env.{u}, eval ρ a ⊑ eval ρ b := Reduction.validity ..

example {a : Term} (p : Omega.Reduction.plain a) :
    eval emptyEnv.{u} a ≠ eval emptyEnv (.box .bot) := Reduction.no_box p

example (c : Certificate) : c.hide.check ↔ c.check := c.hide_iff
example (c : Certificate) : c.hide.levels = [] ∧
    Omega.Reduction.plain c.hide.lhs ∧ Omega.Reduction.plain c.hide.rhs := c.plain

example (ρ : Env.{u}) : holds ρ polyId.hide.rhs :=
  Certificate.sound (c := polyId.hide)
    (polyId.hide_iff.mpr (by decide +kernel)) ρ ground (runtime .nil) rfl

end Reduction

section Programs

open Program

example (c : Bundle) : (Certificate.program c).check ↔ c.check := Certificate.program_iff c

example (ρ : Env.{u}) (a b : T) : eval ρ (contract (base a) (base b)) =
    spread ((T.pi a b).den (model ρ)) :=
  (contract_base ρ a b).trans (eval_base ..)

-- Even the non-function [] has the unique empty graph on ∅.
-- Callability is an independent condition for realizing that graph.
example (ρ : Env.{u}) : holds ρ (typed (table truth .bot) (piTy .bot .bot)) ∧
    ¬holds ρ (typed truth (contract .bot .bot)) := by
  constructor
  · exact pi_intro IsSmall.bot (fun _ k => k.elim)
  · intro h
    obtain ⟨v,e,k⟩ := callable_iff.mp ((realization ..).mp h).1
    have d : Val.nil = v := runtime_inj (one_inj e)
    cases d; contradiction

-- A mathematical input cannot silently disappear from a total contract.
example (ρ : Env.{u}) (b : Term) : eval ρ (contract (.box .bot) b) = empty := by
  apply Ty.ext
  · intro z k
    obtain ⟨_,_,_,p⟩ := (eval_contract ..).mp k
    obtain ⟨_,_,e,_⟩ := p _ IsSmall.bot.witness
    exact box_runtime (e ▸ IsSmall.bot.witness)
  · intro _ k; contradiction

example (ρ : Env.{u}) : holds ρ (represents copyCode allLists (idFn allLists)) :=
  Certificate.sound (c := copySpec) (by decide +kernel) ρ ground (runtime .nil) rfl

example (ρ : Env.{u}) : holds ρ separation :=
  Certificate.sound (c := anti) (by decide +kernel) ρ ground (runtime .nil) rfl

end Programs

section Strata

open Strata

example (i : Nat) : stage.{u} (i+1) = stage i ↔ stage.{u} i = codes := stops_iff i
example (i : Nat) : higherSet.{u} (stage i) = stage i ↔ Supports.{u} i := higher_stage_iff i
example (d : Subset.{u}) (c : Hereditary d) (i : Nat) :
    d ⊑ stage i ∨ stage (i+1) ⊑ d := immediate i c
example (d : Subset.{u}) (c : Hereditary d) (ρ : Env.{u}) (i : Nat) :
    satisfies d ρ (requirement i) ↔ Room d i := local_requirement c i
example (d : Subset.{u}) (c : Hereditary d) (ρ : Env.{u}) :
    satisfies d ρ unbounded ↔ ¬ finite d := finite_model c
example (d : Subset.{u}) (c : Hereditary d) (ρ : Env.{u}) (i : Nat) :
    within (domain d) ρ (towerAt (.lit (T.encode i))) = d ⋒ stage i :=
  local_at c (i := i) rfl

-- Even if the larger host has a name for every set in the
-- old model, it may not use that name to change the old answer.
example (ρ : Env.{u}) :
    IsSmall (higherSet.{u} any) ∧
    within (higherSet.{u} any) (raise ρ) (.box top) = empty := by
  refine ⟨higher_small _,?_⟩
  rw [← host_transfer,eval_box,eval_top,unboxed top_large,higher_empty]

example (ρ : Env.{u}) (t : Term) :
    higherSet (eval ρ (model (inner 0) t)) = eval (raise ρ) (model (inner 0) t) :=
  stage_transfer ground ρ t

-- No circular hypothesis even for induction over all universes.
example : Certificate.check (Examples.layer (.induction .bot) (hyp 0)) = false := by decide +kernel
example : Certificate.check (Examples.layer (.induction .bot) (hyp 1)) = false := by decide +kernel
example : Certificate.check (Examples.layer (.index numbers) num0) = false := by decide +kernel
example : Certificate.check (Examples.layer (.lift (inner 0) (inner 1) (domainTy (inner 0)))
    (towerGrowth ++ inside (domainTy (inner 0)) (domainTy (inner 0)) refl)) = false :=
  by decide +kernel

end Strata

section Reflection
open Strata
open Omega.Pure (Small)

variable {U V : Subset.{u}} {a b d : Term}

example (c : Hereditary U) (s : a.valid 0) (v : Val) (ρ : Env.{u}) :
    within (domain U) ρ (Reduction.hide a) (runtime v) ↔ within (domain U) ρ a (runtime v) :=
  Relative.runtime_iff c s v
example (c : Hereditary U) {n : Nat} (s : a.valid n) (k : b.valid n) :
    (∀ ρ, within (domain U) ρ Small.leaves.expand ⊑ within (domain U) ρ (Pure.ask n a b).expand) ↔
      ∀ ρ, within (domain U) ρ a ⊑ within (domain U) ρ b := Pure.exact_query c s k
example (c : Hereditary U) (P : Ty Nat) :
    Pure.Defines U P ↔ ∃ t : Small, t.expand.valid 0 ∧
      ∀ n, within (domain U) emptyEnv t.expand (num n) ↔ P n := Pure.numerical c P
example (c : Hereditary U) : ¬Local.Defines U (fun n => n % 2 = 0) := (Local.essential c).2

example (c : Hereditary U) : ¬ Truth.Reflects U U := Truth.no_reflection c
example (h : Truth.Step U V) (ρ) (k : within (domain V) ρ d = U) (t : Term) :
    within (domain V) ρ (Truth.interpret d (.lit (Limit.code t))) =
      within (domain U) emptyEnv t := Truth.interpret_code h k t rfl
example (h : Truth.Step U V) (ρ) (k : within (domain V) ρ d = U)
    (s : a.valid 0) (t : b.valid 0) :
    within (domain V) ρ (Truth.reflects d) (runtime (Limit.code (Term.inc a b))) ↔
      ∀ σ, within (domain U) σ a ⊑ within (domain U) σ b := Truth.reflects_subtyping h k s t

-- A higher universe can answer every smaller inclusion. The converse fails.
example : Truth.Reflects (stage.{u+1} 0) (stage 1) :=
  (Truth.exact_reflection 0 1).mpr ⟨by decide,first⟩
example : ¬ Truth.Reflects (stage.{u} 1) (stage 0) :=
  fun p => (Nat.not_lt_of_le (by decide : 0 ≤ 1)) ((Truth.exact_reflection 1 0).mp p).1
example : Truth.Stronger (stage.{u+2} 1) (stage 2) :=
  (Truth.exact_gain 1 2).mpr ⟨by decide,second⟩
example (h : ∀ i, Supports.{u} i) :
    ∃ P, Pure.Defines.{u} limit P ∧ ∀ i, ¬ Pure.Defines (stage.{u} i) P :=
  Truth.at_limit.mpr h

example (b : Bundle) : (Certificate.toReflection b).check ↔ b.check :=
  Certificate.toReflection_iff b
example (c : Algebra.Certificate) :
    (Certificate.toReflection (Bundle.transfer c)).check ↔ c.check :=
  (Certificate.toReflection_iff _).trans (Bundle.transfer_iff _)

-- No circular discharge of the size premise or the reflected inclusion.
example : { reflectYes with levels := [] }.check = false := by decide +kernel
example : { reflectYes with proof := reflectYes.proof.take 3 }.check = false := by decide +kernel
example : Certificate.check (reflect (.quote (inner 0) truth .bot)
    (inside truth .bot refl)) = false := by decide +kernel
example : Certificate.check (theoremOf truth
    [.reflect (.read names (.var 1000000000))]) = false := by decide +kernel
example : Certificate.check (theoremOf (Reflection.test names .bot .bot).title
    [.reflect (.test names .bot .bot),.layer .outer,.order .refl]) = false := by decide +kernel
end Reflection

end ProofSTT.Foundation.Universe.Tests
