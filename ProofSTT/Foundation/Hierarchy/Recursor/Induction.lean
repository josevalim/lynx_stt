import ProofSTT.Foundation.Hierarchy.Recursor.Equations

/-!
The dependent induction motive asserts **both** existence of a unique
point and its membership in B(n). The step expression is checked
under exactly two local declarations, n : ℕ and y : B(n).
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

def body (j : Nat) (z s : Term) := compute j z.up (liftTwo s) (.var 0)
def after (b : Term) := b.under.inst (successor (.var 0))
def motive (j : Nat) (z s b : Term) := typed j (body j z s) b

abbrev Step (Γ : Scope) (Δ : Context) (j : Nat) (b s : Term) :=
  Proof (j::0::Γ) (extend (extend Δ 0 numbers) j b) (typed j s (after b).up)

variable {Γ : Scope} {Δ : Context} {j : Nat} {s z x y b : Term}

theorem under_typed (j x a) : (typed j x a).under = typed j x.under a.under := by
  let σ := Term.var ∘ Nat.succ
  have e : liftSub σ = Term.var ∘ T.liftRen Nat.succ := by
    funext n; cases n <;> rfl
  have h := bind_typed (liftSub σ) j x a
  simpa only [e,Term.under,← bind_rename,bind_id] using h

theorem after_typed (j x b) : after (typed j x b) = typed j (after x) (after b) := by
  rw [after,under_typed,inst_typed]; rfl

theorem after_body (j z s) : after (body j z s) =
    compute j z.up (liftTwo s) (successor (.var 0)) := by
  have e : (body j z s).under = body j z.up (liftTwo s) := by
    simp only [body,compute,← up_graph]
    have k : ∀ a : Term, (out j a.up (.var 0)).under = out j a.up.up (.var 0) := by
      intro a
      let σ := Term.var ∘ Nat.succ
      have g : liftSub σ = Term.var ∘ T.liftRen Nat.succ := by funext n; cases n <;> rfl
      have d := bind_out j (liftSub σ) a.up (.var 0)
      rw [bind_up] at d
      change _ = out _ _ (.var 0) at d
      rw [g,← bind_rename,bind_id] at d
      simp only [σ,← bind_rename,bind_id] at d
      exact d
    exact k _
  rw [after,e,body,inst_compute]

theorem inst_motive (j z s b x) :
    (motive j z s b).inst x = typed j (compute j z s x) (b.inst x) := by
  rw [motive,inst_typed,body,inst_compute]

theorem valid_after (v : b.valid (0::Γ) j) : (after b).valid (0::Γ) j :=
  valid_inst (valid_under_at v _) (valid_prod (a := truth) rfl (valid_here ..))

theorem valid_body (u : z.valid Γ j) (h : s.valid (j::0::Γ) j) : (body j z s).valid (0::Γ) j :=
  valid_compute (valid_up u _) (valid_liftTwo h _) (valid_here ..)

theorem here_step (s x : Term) : applyStep (liftTwo s) (.var 0) x = s.inst x := by
  rw [applyStep,specializeAt,liftTwo,bind_rename]
  have e : liftSub (push (.var 0) Term.var) ∘ T.liftRen (T.liftRen Nat.succ) = Term.var := by
    funext n; rcases n with _|_|n <;> rfl
  rw [e,bind_id]

def start (u : Proof Γ Δ (typed j z (b.inst truth))) (h : s.valid (j::0::Γ) j) :
    Proof Γ Δ ((motive j z s b).inst truth) :=
  (u.castPoint (zeroEq u.ctx u.point h).flipped).convert rfl (inst_motive ..).symm

def stepProof (u : z.valid Γ j) (d : Step Γ Δ j b s) : Proof Γ Δ (Peano.step (motive j z s b)) := by
  let w := d.ctx.parent
  let v := d.ctx.domain
  let t := d.point
  let p := valid_typed (valid_body u t) v
  let m := w.cons (a := truth) rfl p
  let init : Proof _ _ (typed j (body j z s) b) := hyp m 0
  let rule := (universal d).insert (d := truth) rfl p
  have stepTerm := rule.specialize init.projectL init.projectR.read
  rw [inst_typed,inst_up] at stepTerm
  let n := (variable0 w).insert (d := truth) rfl p
  let e := stepEq (valid_up u _) (valid_liftTwo t _) n init.projectL
  rw [here_step] at e
  have endStep := stepTerm.castPoint e.flipped
  have h : after (motive j z s b) = typed j (compute j z.up (liftTwo s) (successor (.var 0))) (after b) := by
    rw [motive,after_typed,after_body]
  exact universal (Derivation.introH (endStep.convert rfl h.symm))

def induction (u : Proof Γ Δ (typed j z (b.inst truth))) (d : Step Γ Δ j b s) :
    Proof Γ Δ (every 0 numbers (motive j z s b)) :=
  Peano.induction (valid_typed (valid_body u.point d.point) d.ctx.domain)
    (start u d.point) (stepProof u.point d)

def result (u : Proof Γ Δ (typed j z (b.inst truth))) (d : Step Γ Δ j b s)
    (n : Proof Γ Δ (typed 0 x numbers)) :
    Proof Γ Δ (typed j (compute j z s x) (b.inst x)) :=
  ((induction u d).specialize n.projectL n.projectR.read).convert rfl (inst_motive ..)

end ProofSTT.Foundation.Hierarchy.Recursor
