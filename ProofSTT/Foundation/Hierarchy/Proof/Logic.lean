import ProofSTT.Foundation.Hierarchy.Proof.Binders
import ProofSTT.Foundation.Hierarchy.Proof.Substitution

/-!
Deduction across ranks, entirely by composition of replayable streams.
The only use of a semantic proof is in the separate soundness theorem.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b p q x y t : Term}

theorem Term.of_valid_inc (h : (inc i a b).valid Γ 0) : a.valid Γ i ∧ b.valid Γ i := by
  simpa [inc,notP,diff,squash,truth,valid] using h

theorem Term.valid_typed (h : x.valid Γ i) (k : a.valid Γ i) : (typed i x a).valid Γ 0 :=
  valid_meet (valid_single h) (valid_inc h k)

namespace Derivation

def idTruth (w : Scoped Γ Δ) : Proof Γ Δ truth := refl w rfl

def squashIntro (s : Proof Γ Δ (single i x)) (m : Derivation Γ Δ i x a) :
    Proof Γ Δ (squash i a) := unionR (b := truth) rfl s m (idTruth s.ctx)

def squashEmpty (p : Derivation Γ Δ i a .bot) : Derivation Γ Δ 0 (squash i a) .bot := by
  apply cut p
  let w := (p.ctx.cons p.src p.dst).extend p.src
  have n : Derivation (i::Γ) _ i a.up .bot := hyp w 2
  exact unionL (empty (fresh w) ((bound w).trans n) rfl rfl)

def reflect (p : Derivation Γ Δ i a b) : Proof Γ Δ (inc i a b) := by
  let w := (p.ctx.cons p.src p.dst).extend (valid_diff p.src p.dst)
  have old : Derivation (i::Γ) _ i a.up b.up := hyp w 2
  exact (idTruth p.ctx).both (cut p (disjoint (unionL (b := truth) (empty (fresh w)
    ((bound w).trans old.contra) rfl rfl))))

def read (u : Proof Γ Δ (inc i a b)) : Derivation Γ Δ i a b := by
  let v := of_valid_inc u.dst
  let w := u.ctx.cons u.src u.dst
  apply cut u
  apply split (hyp (w.cons v.1 v.2) 0)
  let r := w.extend (valid_diff v.1 v.2)
  have no : Proof (i::Γ) _ (inc i a.up b.up) := hyp r 2
  exact empty (literal r .nil)
    ((squashIntro (fresh r) (bound r)).contradiction no.projectR)
    (valid_up v.1 _) (valid_up v.2 _)

def reflectEq (u : Derivation Γ Δ i a b) (v : Derivation Γ Δ i b a) :
    Proof Γ Δ (eqv i a b) := u.reflect.both v.reflect

def readEq (u : Proof Γ Δ (eqv i a b)) : Derivation Γ Δ i a b := u.projectL.read

def congruence (s : t.valid (i::Γ) j) (u : Proof Γ Δ (eqv i a b)) :
    Proof Γ Δ (eqv j (t.inst a) (t.inst b)) :=
  reflectEq (replace s u.readEq u.projectR.read) (replace s u.projectR.read u.readEq)

def transport (s : t.valid (i::Γ) j) (u : Proof Γ Δ (eqv i a b))
    (v : Derivation Γ Δ j x (t.inst a)) : Derivation Γ Δ j x (t.inst b) :=
  v.trans (replace s u.readEq u.projectR.read)

def typing (s : Proof Γ Δ (single i x)) (m : Derivation Γ Δ i x a) :
    Proof Γ Δ (typed i x a) := s.both m.reflect

def negative (w : Scoped (0::Γ) (extend Δ 0 (diff truth p))) :
    Proof (0::Γ) (extend Δ 0 (diff truth p)) (notP p.up) :=
  (unique (literal w .nil) (fresh w) (bound w).projectL).trans (bound w)

def introH (u : Proof Γ (⟨0,truth,p⟩::Δ) q) : Proof Γ Δ (imp p q) :=
  let s := valid_diff (a := truth) u.src u.ctx.head.2
  split (u.inr s) ((negative (u.ctx.tail.extend s)).inl (valid_up u.dst _))

def mp (u : Proof Γ Δ (imp p q)) (v : Proof Γ Δ p) : Proof Γ Δ q :=
  let shq : q.valid Γ 0 := (Bool.and_eq_true_iff.mp u.dst).2
  let k := refl v.ctx (a := .neg p) v.dst
  let bad := contradiction (v.left k.src) (k.right v.src)
  u.trans (casesOnJoin (bad.trans (bot u.ctx shq)) (refl u.ctx shq))

def byContra (u : Proof Γ (⟨0,truth,notP p⟩::Δ) .bot) : Proof Γ Δ p := by
  let h := introH u
  let w := h.ctx.cons h.src h.dst
  let s : p.valid Γ 0 := (Bool.and_eq_true_iff.mp u.ctx.head.2).2
  apply cut h
  apply split (hyp (w.cons h.src s) 0)
  let r := w.extend (valid_diff h.src s)
  have no : Proof (0::Γ) _ (imp (notP p.up) .bot) := hyp r 2
  exact (no.mp (negative r)).trans (bot r (valid_up s _))

def generalize (u : Proof (i::Γ) (liftCtx Δ) p) : Proof Γ Δ (everyType i p) :=
  (idTruth u.ctx.drop).both (allR (a := truth) u)

def instantiate (u : Proof Γ Δ (everyType i p)) (s : x.valid Γ i) :
    Proof Γ Δ (p.inst x) :=
  let h : p.valid (i::Γ) 0 := u.projectR.dst
  u.projectR.trans (allL h s (refl u.ctx (valid_inst h s)))

def universal (u : Proof (i::Γ) (extend Δ i a) p) : Proof Γ Δ (every i a p) :=
  (idTruth u.ctx.parent).both (interR (c := truth) u)

def specialize (u : Proof Γ Δ (every i a p)) (s : Proof Γ Δ (single i x))
    (m : Derivation Γ Δ i x a) : Proof Γ Δ (p.inst x) :=
  let h : p.valid (i::Γ) 0 := (Bool.and_eq_true_iff.mp u.projectR.dst).2
  u.projectR.trans (interL h s m (refl u.ctx (valid_inst h m.src)))

def selectR (u : Proof Γ Δ p) (h : a.valid Γ i) : Derivation Γ Δ i a (select p a) :=
  unionR (valid_up h 0) (literal u.ctx .nil) ((idTruth u.ctx).both u)
    (by rw [inst_up]; exact refl u.ctx h)

def selected (w : Scoped (0::Γ) (extend Δ 0 (.meet truth p))) :
    Proof (0::Γ) (extend Δ 0 (.meet truth p)) p.up :=
  ((unique (literal w .nil) (fresh w) (bound w).projectL).trans (bound w)).projectR

end Derivation
end ProofSTT.Foundation.Hierarchy
