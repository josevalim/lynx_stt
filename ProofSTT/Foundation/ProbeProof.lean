import ProofSTT.Foundation.Probe
import ProofSTT.Foundation.Boundary

/-! Proofs of elimination of the *dependent body* of any indexed union.
All instructions use the unchanged checker. -/
namespace ProofSTT.Foundation
open T

namespace D
variable {Γ : Context} {a b x y : T}

/-- The executable identity also reflects an inclusion at proof level. -/
def fromIdentity (u : D Γ (.lam (.var 0)) (.arr a b)) : D Γ a b := by
  apply cut u
  apply value
  let Δ := extend ((.lam (.var 0),.arr a b)::Γ) a
  let s := fresh ((.lam (.var 0),.arr a b)::Γ) a
  have r : D Δ (.lam (.var 0)) (.arr (.var 0) b.up) :=
    (hyp 2).trans (arr (bound _ _) (refl _))
  have k := r.both (idTotal (greatest (.var 0)))
  exact (imageIn s (idTotal (refl _))).trans
    (result (literal _) s (k.trans (combine _ _))).projectR.read

theorem identity_iff : Nonempty (D Γ (.lam (.var 0)) (.arr a b)) ↔ Nonempty (D Γ a b) :=
  ⟨fun ⟨h⟩ => ⟨fromIdentity h⟩,fun ⟨h⟩ => ⟨identity [] h⟩⟩

end D

namespace Boundary
open D

def present (a : T) := T.iUnion a top
def atomOf (x : T) := T.meet (present x) (.all (.neg
  (.meet (present (.meet x.up (.var 0))) (present (diff x.up (.var 0))))))
def clause (a b x : T) := T.meet (atomOf x) (.meet (.neg (present (diff x a))) b)

variable {Γ : Context} {a b x y z : T}

def found (s : D Γ truth (single x)) (h : D Γ x a) (z : T) : D Γ z (present a) :=
  unionR top s h (greatest _)

def missing (m : D Γ a .bot) (z : T) : D Γ z (.neg (present a)) :=
  disjoint (cut m (unionL (empty (fresh _ _) ((bound _ _).trans (hyp 2)))))

def excludeDiff (h : D Γ x a) (z : T) : D Γ z (.neg (present (diff x a))) :=
  missing (contradiction h.left (refl _).right) z

def atomicIn (s : D Γ truth (single x)) (z : T) : D Γ z (atomOf x) := by
  refine both (found s (refl _) z) ?_
  apply cut s
  apply allR
  apply split x.up (.var 0)
  · apply disjoint
    exact right ((excludeDiff (hyp 0) _).disjoint)
  · let Δ := extend (liftCtx ((truth,single x)::Γ)) (diff x.up (.var 0))
    have singleX : D Δ truth (single x.up.up) := hyp 2 (by rw [← up_single,← up_single]; rfl)
    have m : D Δ x.up.up (.neg (.var 1)) :=
      (unique singleX (fresh _ _) (bound _ _).projectL).trans (bound _ _).projectR
    apply disjoint
    exact left (disjoint (missing (contradiction (right (refl _)) m.left) _))

theorem inst_clause (a b x : T) :
    (clause a.up b (.var 0)).inst x = clause a (b.inst x) x := by
  change clause (a.up.inst x) (b.inst x) x = _
  rw [inst_up]

def forward (a b : T) : D Γ (.iUnion a b) (unionWith test a b) := by
  apply unionL
  change D _ b (ex (clause a.up.under b.under (.var 0)))
  rw [up_under]
  apply exR _ (.var 0)
  rw [inst_clause,here]
  exact (atomicIn (fresh _ _) b).both ((excludeDiff (bound _ _) b).both (refl _))

theorem up_clause (a b x : T) :
    (clause a b x).up = clause a.up b.up x.up := by
  let X := x.up.under
  change T.meet (.meet (present x.up) (.all (.neg
    (.meet (present (.meet X (.var 0))) (present (diff X (.var 0)))))))
    (.meet (.neg (present (diff x.up a.up))) b.up) = _
  unfold X
  rw [up_under]; rfl

def splitAtom {X : T} (s : D Γ truth (single x)) (t : D Γ truth (single y))
    (p : D Γ x X) (q : D Γ y (diff X x)) : D Γ (clause a b X) z := by
  let w := clause a b X
  have n : D Γ w (.all (.neg (.meet (present (.meet X.up (.var 0)))
      (present (diff X.up (.var 0)))))) := left (right (refl _))
  have no := n.specialize x
  change D Γ w (.neg (.meet (present (.meet (X.up.inst x) x))
    (present (diff (X.up.inst x) x)))) at no
  rw [inst_up] at no
  exact (contradiction ((found s (p.both (refl _)) w).both (found t q w)) no).trans (absurd _)

def outside {X : T} (s : D Γ truth (single x)) (d : D Γ x (diff X a)) :
    D Γ (clause a b X) z :=
  (contradiction (found s d _) (right (left (refl _)))).trans (absurd _)

def choose (a b X : T) :
    D Γ (clause a (b.inst X) X) (.iUnion a b) := by
  apply split X .bot
  · exact (contradiction (left (left (refl _))) (missing (hyp 0) _)).trans (absurd _)
  rw [up_clause,← inst_shift]
  apply split X.up (.var 0)
  · apply split (.var 0) a.up
    · exact unionR b.under (hyp 2) (hyp 0)
        ((right (right (refl _))).trans (replace b.under (hyp 1) (hyp 3).projectL))
    · rw [up_clause]
      exact outside (hyp 0) (((hyp 1).projectL.trans (hyp 4).projectL).both (hyp 1).projectR)
  · rw [up_clause]
    exact splitAtom (hyp 2) (hyp 0) (hyp 3).projectL (hyp 1)

def backward (a b : T) : D Γ (unionWith test a b) (.iUnion a b) := by
  apply exL
  have k := choose (Γ := liftCtx Γ) a.up b.under (.var 0)
  rw [here] at k
  exact k

end Boundary
end ProofSTT.Foundation

namespace ProofSTT.Foundation.Boundary
open T D

structure Conversion (a b : T) where
  toRight : ∀ {Γ}, D Γ a b
  toLeft : ∀ {Γ}, D Γ b a

namespace Conversion

variable {a b c d : T}

def same (t : T) : Conversion t t := ⟨refl _,refl _⟩

def join (l : Conversion a c) (r : Conversion b d) : Conversion (.join a b) (.join c d) :=
  ⟨casesOnJoin l.toRight.inl r.toRight.inr,casesOnJoin l.toLeft.inl r.toLeft.inr⟩

def meet (l : Conversion a c) (r : Conversion b d) : Conversion (.meet a b) (.meet c d) :=
  ⟨l.toRight.left.both r.toRight.right,l.toLeft.left.both r.toLeft.right⟩

def arr (l : Conversion a c) (r : Conversion b d) : Conversion (.arr a b) (.arr c d) :=
  ⟨D.arr l.toLeft r.toRight,D.arr l.toRight r.toLeft⟩

def prod (l : Conversion a c) (r : Conversion b d) : Conversion (.prod a b) (.prod c d) :=
  ⟨D.prod l.toRight r.toRight,D.prod l.toLeft r.toLeft⟩

def neg (p : Conversion a b) : Conversion (.neg a) (.neg b) := ⟨D.neg p.toLeft,D.neg p.toRight⟩
def all (p : Conversion a b) : Conversion (.all a) (.all b) := ⟨allMono p.toRight,allMono p.toLeft⟩

def union (l : Conversion a c) (r : Conversion b d) :
    Conversion (.iUnion a b) (unionWith test c d) :=
  ⟨(unionMono l.toRight r.toRight).trans (forward _ _),
    (backward _ _).trans (unionMono l.toLeft r.toLeft)⟩

end Conversion

def conversion : (a : T) → Conversion a (compile test a)
  | .join a b => (conversion a).join (conversion b)
  | .meet a b => (conversion a).meet (conversion b)
  | .arr a b => (conversion a).arr (conversion b)
  | .prod a b => (conversion a).prod (conversion b)
  | .neg a => (conversion a).neg
  | .all a => (conversion a).all
  | .iUnion a b => (conversion a).union (conversion b)
  | .var n => .same (.var n)
  | .lit v => .same (.lit v)
  | .bot => .same .bot

variable {Γ : Context} {a b : T}

/-- The conversion changes the theorem's endpoints. Intermediate proof
steps may still use the full syntax and its ordinary binder rules. -/
def lower (p : D Γ a b) : D Γ (compile test a) (compile test b) :=
  (conversion a).toLeft.trans (p.trans (conversion b).toRight)

def raise (p : D Γ (compile test a) (compile test b)) : D Γ a b :=
  (conversion a).toRight.trans (p.trans (conversion b).toLeft)

theorem proof_iff : Nonempty (D Γ (compile test a) (compile test b)) ↔ Nonempty (D Γ a b) :=
  ⟨fun ⟨h⟩ => ⟨raise h⟩,fun ⟨h⟩ => ⟨lower h⟩⟩

theorem lower_checked (p : D [] a b) (h : a.scopedAt 0) (k : b.scopedAt 0) :
    (lower p).certificate.check :=
  checked _ (scoped_compile rfl h) (scoped_compile rfl k)

end ProofSTT.Foundation.Boundary
