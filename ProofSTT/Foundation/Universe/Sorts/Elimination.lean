import ProofSTT.Foundation.Universe.Sorts.Identity

/-! Dependent elimination into arbitrary types. For a truncation the
computation rule is possible exactly for branches agreeing on all
witnesses. The condition itself is a finite type expression. -/
namespace ProofSTT.Foundation.Universe.Sorts
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u

variable {ρ : Env.{u}} {x y a b p q t r s f g : Term}
  {A B U : Subset.{u}} {v w : Obj.{u}} {i j k n : Nat}

/-- Slot zero in the motive is the proof, slot one is the endpoint. -/
def motiveAt (b x p : Term) := (b.inst p.up).inst x

theorem at_motive (ρ : Env.{u}) (b x p) :
    eval ρ (motiveAt b x p) = eval (push (eval ρ p) (push (eval ρ x) ρ)) b := by
  rw [motiveAt,eval_inst,eval_inst,eval_up]

/-- Equality elimination with a motive depending on both the varying
endpoint and its equality proof. The data term is unchanged. -/
theorem J (h : holds ρ (typed x a)) (k : holds ρ (typed y a))
    (e : holds ρ (typed p (identity x y)))
    (d : holds ρ (typed t (motiveAt b x truth))) :
    holds ρ (typed t (motiveAt b y p)) := by
  obtain ⟨v,u,_⟩ := holds_typed.mp h
  obtain ⟨w,z,_⟩ := holds_typed.mp k
  obtain ⟨i,o⟩ := (proof_iff_true (test_sort ..)).mp e
  have c := (identity_eq u z).mp o
  rw [holds_typed,at_motive,i,z,← c,← u,← at_motive]
  exact holds_typed.mp d

theorem truncation (ρ : Env.{u}) (a : Term) : holds ρ (hasSort (squash a) 0) := by
  rw [at_zero]
  exact fun _ h => by obtain ⟨_,_,p⟩ := h; exact p

theorem truncate (d : holds ρ (typed x a)) : holds ρ (typed truth (squash a)) := by
  obtain ⟨_,_,m⟩ := holds_typed.mp d
  exact (as_proof ..).mpr ((holds_squash ..).mpr ⟨_,m⟩)

/-- The term t has one free witness variable. -/
def coherent (a t : Term) := every a (every a.up (eqv t.up t.under))

theorem coherent_iff (ρ : Env.{u}) (a t) : holds ρ (coherent a t) ↔
    ∀ v, eval ρ a v → ∀ w, eval ρ a w → family ρ t v = family ρ t w := by
  simp only [coherent,holds_every,eval_up,holds_eqv,eval_under,family]

theorem agreement (c : holds ρ (coherent a t)) (k : eval ρ a v) :
    eval ρ (.iUnion a t) = family ρ t v := by
  funext z; apply propext
  rw [eval_union]
  exact ⟨by rintro ⟨w,m,p⟩; exact (congrFun ((coherent_iff ..).mp c w m v k) z).mp p,
    fun p => ⟨v,k,p⟩⟩

theorem trunc_beta (c : holds ρ (coherent a t)) (d : holds ρ (typed x a)) :
    eval ρ (.iUnion a t) = eval ρ (t.inst x) := by
  obtain ⟨_,p,k⟩ := holds_typed.mp d
  rw [agreement c k,eval_inst,p]; rfl

/-- Eliminate a proof of inhabitation into the family b over the
proof. The branch t receives a witness, hence its type b[truth] is
weakened once. No restriction on the rank of the target is needed. -/
theorem trunc_elim (e : holds ρ (typed p (squash a)))
    (k : Under ρ a (typed t (b.inst truth).up)) (c : holds ρ (coherent a t)) :
    holds ρ (typed (.iUnion a t) (b.inst p)) := by
  obtain ⟨i,h⟩ := (proof_iff_true (truncation ..)).mp e
  obtain ⟨v,u⟩ := (holds_squash ..).mp h
  have q := holds_typed.mp (k _ u)
  rw [eval_up] at q
  rw [holds_typed,agreement c u,eval_inst,i,← eval_inst]
  exact q

/-- If every branch returns a proof, coherence follows without an
extra premise, even for different propositional fibers. -/
theorem proofs_cohere (d : Under ρ a (hasSort b 0)) (p : Under ρ a (typed t b)) :
    holds ρ (coherent a t) := by
  rw [coherent_iff]
  intro v m w k
  exact (erase (d v m) (p v m)).trans (erase (d w k) (p w k)).symm

/-- Any computation observing only the proof must give the same answer
for every way to produce it. A single indexed union suffices conversely. -/
theorem factor_iff (ρ : Env.{u}) (a t : Term) :
    (∃ r : Term, ∀ v, eval ρ a v → eval ρ (r.inst truth) = family ρ t v) ↔
      holds ρ (coherent a t) := by
  constructor
  · rintro ⟨r,h⟩
    exact (coherent_iff ..).mpr fun _ m _ k => (h _ m).symm.trans (h _ k)
  · intro h
    refine ⟨(Term.iUnion a t).up,fun v m => ?_⟩
    rw [eval_inst,eval_up,agreement h m]

theorem recover_iff (ρ : Env.{u}) (a : Term) :
    (∃ r : Term, ∀ v, eval ρ a v → eval ρ (r.inst truth) = one v) ↔
      ∀ v w, eval ρ a v → eval ρ a w → v = w := by
  change (∃ r : Term, ∀ v, eval ρ a v → eval ρ (r.inst truth) = family ρ (.var 0) v) ↔ _
  rw [factor_iff,coherent_iff]
  constructor
  · intro h v w m k; exact (congrFun (h v m w k) v).mp rfl
  · intro h v m w k; rw [h v w m k]

end ProofSTT.Foundation.Universe.Sorts
