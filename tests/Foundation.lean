import ProofSTT.Foundation

/-! Regression tests for the revised, closure-based foundation. -/
namespace ProofSTT.Foundation.Tests
open Ty T Execution

def blank : Model := fun _ => Ty.empty
def ok := Val.atom "ok"
def yes := Val.closure (.var 0) []
def boom := Val.closure (.app .nil (.var 0)) []

-- One unit of fuel yields the same inconclusive answer in all three cases.
example : run 1 (.call yes ok) = none := rfl
example : run 1 (.call boom ok) = none := rfl
example : run 1 (.call forever ok) = none := rfl
example : run 2 (.call yes ok) = some (.ok ok) := rfl
example : run 3 (.call boom ok) = some .error := rfl
example : Diverges (.call forever ok) := forever_diverges _
example : ¬Diverges (.call yes ok) := fun h => (Execution.diverges_iff _).mp h |>.2 ⟨_,identity ok⟩
example : ¬Diverges (.call boom ok) := fun h => (Execution.diverges_iff _).mp h |>.1 (bad_error ok)
example : run 4 (.eval [] (.var 0)) = some .error := rfl
example : run 8 (.eval [] (.ifNil .nil .nil (.var 0))) = some (.ok .nil) := rfl
example : run 3 (.eval [] (.cons (.var 0) (.app (.lam self) (.lam self)))) = some .error := rfl

-- The two arrows differ at every nonempty domain, and agree on the empty domain.
example : (T.arr (.lit ok) .bot).den blank forever :=
  (ordinary.diverges ..).mpr ⟨trivial,forever_diverges _⟩
example : ¬(T.arr (.lit ok) top).den blank boom :=
  fun k => (k.2 ok rfl).1 (bad_error _)
example (a b : T) : (total a b).den blank = (a.den blank ⇛ b.den blank) := den_total ..
example : ¬(total (.lit ok) top).den blank forever := by
  intro h; obtain ⟨_,r,_⟩ := ((total_iff ..).mp h).2 ok rfl
  exact ((Execution.diverges_iff _).mp (forever_diverges ok)).2 ⟨_,r⟩
example : (total .bot .bot).den blank boom := by rw [total_empty]; trivial
example : ¬(total .bot top).den blank .nil := by rw [total_empty]; exact id
example : (pi .bot .bot).den blank = callable := pi_empty ..
example : holds ordinary blank (returns (.lit yes) (.lit ok) (.lit ok)) :=
  (returns_iff _ (eval_lit ..) (eval_lit ..) (eval_lit ..)).mpr (identity ok)
example : holds ordinary blank (failsAt (.lit boom) .nil) :=
  (fails_iff _ (eval_lit ..) (eval_lit ..)).mpr (bad_error _)
example : holds ordinary blank (divergesAt (.lit forever) .nil) :=
  (diverges_iff _ (eval_lit ..) (eval_lit ..)).mpr (forever_diverges _)

-- No part of the proof of these truth conditions needs arrows.
example (op : Arrow) (a b : T) :
    eval op blank (inc a b) .nil ↔ eval op blank a ⊑ eval op blank b := holds_inc ..
example : (whenTrue (inc .bot .bot) (atom "data")).den blank (.atom "data") :=
  (eval_when ..).mpr ⟨⟨.nil,(holds_inc ..).mpr (Ty.refl _)⟩,rfl⟩
example : ¬(squash (atom "data")).den blank ok := by
  intro h; cases ((eval_squash ..).mp h).1
example (a : T) : (iUnion (.var 0) (.prod (.var 0) (.var 1))).inst a =
    .iUnion a (.prod (.var 0) a.up) := rfl
example : ¬(iUnion (.var 0) .nil).scopedAt 0 := by decide
example : (iUnion .nil (.all (.prod (.var 0) (.var 1)))).scopedAt 0 := by decide
example (ρ : Model) : (Legacy.embed (.pi .bot .nil)).den ρ .nil ∧
    ¬(pi .bot (Legacy.embed .nil)).den ρ .nil := Legacy.pi_difference ..

-- Mandatory recursive identity example. Discarding the third unfolding loses the arrow.
example (ρ : Model) : ¬Regression.body.stage ρ 2 Regression.ident := Regression.two_fail _
example (ρ : Model) : Regression.body.stage ρ 3 Regression.ident := Regression.three_succeed _
example (ρ : Model) : Regression.tree.den ρ Regression.ident := Regression.identity_mem _
example (ρ : Model) : (T.arr Regression.input Regression.tree).den ρ ⊑ Regression.tree.den ρ :=
  Regression.arrow_sub _
example : Examples.identityIn.certificate.check := Examples.identityIn.checked rfl (by decide)
example : Examples.arrowIn.certificate.check := Examples.arrowIn.checked (by decide) (by decide)
example : Examples.inductionProof.certificate.check := Examples.inductionProof.checked rfl (by decide)
example (ρ : Model) : Regression.jump.mu.den ρ (.atom "limit") := Regression.limit_mem _
example (ρ : Model) (n) : ¬Regression.jump.stage ρ n (.atom "limit") := Regression.no_finite_limit _ _
example : (T.arr (.var 0) .nil).recursive? = none := rfl
example : (T.iUnion (.neg (.var 0)) .nil).recursive? = none := rfl
example : (T.iUnion .nil (.neg (.var 1))).recursive? = none := rfl
example : (T.iUnion (.var 0) (.neg (.var 0))).positive := rfl
example : (T.arr (.neg (.var 0)) (.var 0)).positive := rfl
example (ρ : Model) : ¬holds ordinary ρ (same (.lit Regression.ident) (.lit Regression.captured)) ∧
    holds ordinary ρ (behavioral (.lit Regression.ident) (.lit Regression.captured)) :=
  Regression.different_same_behavior _
example : Static.witness.certificate.check := Static.witness_accepted

-- No truth oracle, no timeout rule, no zero-length cycles or unchecked imports.
example : Certificate.check ⟨truth,inc .nil .bot,[.order (.bool 100)]⟩ = false := by decide
example : Certificate.check ⟨truth,failsAt (.lit boom) .nil,
    [.call (.observe 2 boom .nil .error)]⟩ = false := by decide
example : Certificate.check ⟨truth,divergesAt (.lit yes) .nil,
    [.call (.cycle 0 0 0 yes .nil)]⟩ = false := by decide
example : Certificate.check ⟨truth,divergesAt (.lit delta) (.lit delta),
    [.call (.cycle 1 0 2 delta delta)]⟩ := by decide
example : Certificate.check ⟨truth,.iUnion .bot truth,
    [.bind (.unionR .bot),.order .refl,.order .refl,.order .refl]⟩ = false := by decide
example : Bundle.check ⟨[⟨.nil,.bot,[.refl]⟩],⟨.nil,.nil,[.order .refl]⟩⟩ = false := by decide
example : Bundle.check ⟨[],⟨.nil,.nil,[.order .refl,.order .refl]⟩⟩ = false := by decide

-- Successful termination of a self-applying program, with an exact domain.
example : Thunks.total.certificate.check := Thunks.total.checked rfl (by decide)
example : successfulDomain Thunks.count = Thunks.chain.den blank := Thunks.domain _
example : (Cmd.call Thunks.count Thunks.twoLinks).Runs (encode 2) := ⟨12,rfl⟩
example : (Cmd.call Thunks.spin .nil).Runs Thunks.spin := Thunks.spin_returns
example : ¬Thunks.chain.den blank Thunks.spin := Thunks.rejects_spin _

-- Finite proofs of divergence need not exhibit repeated states.
example (x) : Diverges (.call Growing.loop x) := Growing.diverges x
example (x n i p) : ¬checkCycle n i p (.call Growing.loop x) := Growing.no_cycle x n i p
example (x) : ∃ path : Nat → Cmd, path 0 = .call Growing.loop x ∧
    ∀ i, Demands (path i) (path (i+1)) := (infinite_path _).mp (Growing.diverges x)
example : successfulDomain Selective.fn = one Val.nil := Selective.successful
example : Selective.exact.certificate.check := Selective.exact.checked rfl (by decide)
example : Certificate.check ⟨.lit yes,.arr top .bot,[.call (.safety (.proven (.var 0))),
    .order .refl]⟩ = false := by decide
example : Certificate.check ⟨.lit Growing.loop,.total top .bot,
    (.call (.safety Growing.plan)) :: (Growing.proof (Γ := [])).code.tail⟩ = false := by decide

-- A program observes success, error or divergence, even under higher-order calls.
example (B C D : VTy) (h : ∃ v, C v) :
    ordinary (one Val.nil) B ⊑ ordinary C D ↔ Graph.arrow (one Val.nil) B ⊑ Graph.arrow C D :=
  Observation.graph_iff Observation.nil_test h
example : (T.observed (.lit Regression.ident)).den blank Regression.captured := by
  rw [den_observed]; exact Observation.input_extra
example : ¬holds ordinary blank (squash (recognizer (.lit Regression.ident))) := by
  rw [recognized]; exact Observation.no_identity_test

-- What can be expressed without a dependent indexed union?
open Boundary
example (a b : T) : plain (Point.claim a b) := Point.plain_claim a b
example (a b : T) (ρ : Model) :
    (T.lit yes).den ρ ⊑ (Point.claim a b).den ρ ↔ a.den ρ ⊑ b.den ρ :=
  Point.claim_iff ρ a b
example (a b : T) : (T.meet (.arr a b) (inputBound a)).den blank = (success a b).den blank :=
  success_eq ..
example (a b : T) : (T.meet (.arr a b) (outputBound b)).den blank = (strong a b).den blank :=
  strong_eq ..
example : plain (inputBound (.var 0)) ∧ plain (outputBound (.var 0)) := ⟨rfl,rfl⟩
example : ¬∃ t : T, plain t ∧ ∀ ρ : Model, ρ 0 .nil →
    t.den ρ = (totality (.var 0)).den ρ := no_total_inhabited
example : ¬Expresses false ordinary ∧ Expresses true ordinary ∧
    Expresses false Algebra.contract := ⟨ordinary_gap,constant_body _,old_contract⟩
example (a : T) (op : Arrow) (ρ : Model) : eval op ρ (compile test a) = eval op ρ a :=
  eval_compile (detects_test _) ρ a
example (a b : T) : Nonempty (D [] (compile test a) (compile test b)) ↔ Nonempty (D [] a b) :=
  proof_iff
example : Boundary.reduce ⟨[],⟨truth,.bot,[.order .refl]⟩⟩ = none := by decide

end ProofSTT.Foundation.Tests
