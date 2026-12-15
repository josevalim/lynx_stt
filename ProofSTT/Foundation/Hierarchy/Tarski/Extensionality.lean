import ProofSTT.Foundation.Hierarchy.Tarski.Compiler

/-!
Extensionality is specific to mathematical functions (sets of pairs)
and dependent pairs. Runtime closures at level zero keep their identity.
-/
namespace ProofSTT.Foundation.Hierarchy
open Term Mixed

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i j k : Nat} {a b x y x' y' p q : Term}

def packEq (u : Promotion i k) (v : Promotion j k)
    (l : Proof Γ Δ (eqv i x x')) (r : Proof Γ Δ (eqv j y y')) :
    Proof Γ Δ (eqv k (pack u v x y) (pack u v x' y')) :=
  reflectEq (prod (promote u l.readEq) (promote v r.readEq))
    (prod (promote u l.projectR.read) (promote v r.projectR.read))

def pairExt
    (s : Proof Γ Δ (typed (max i j) p (sum (Promotion.left i j) (Promotion.right i j) a b)))
    (t : Proof Γ Δ (typed (max i j) q (sum (Promotion.left i j) (Promotion.right i j) a b)))
    (l : Proof Γ Δ (eqv i (first (Promotion.left i j) p) (first (Promotion.left i j) q)))
    (r : Proof Γ Δ (eqv j (second (Promotion.right i j) p) (second (Promotion.right i j) q))) :
    Proof Γ Δ (eqv (max i j) p q) :=
  let e := packEq (Promotion.left i j) (Promotion.right i j) l r
  (pairEta s).symm.chain (e.chain (pairEta t))

end Derivation

namespace Tarski.Has
variable {Γ : Telescope} {i j : Nat} {a b c d f g x y p q : E}

def funExt (s : Has Γ (max i j + 1) f (.pi i j a b)) (t : Has Γ (max i j + 1) g (.pi i j a b))
    (h : Proves (.snoc Γ i a) (.eq j (.app i j f.up (.var 0)) (.app i j g.up (.var 0)))) :
    Proves Γ (.eq (max i j + 1) f g) := by
  have v := h.statement
  simp only [E.compile,E.compile_up] at v
  exact ofStatement (Derivation.extensional s.compile t.compile v)

def pairExt (s : Has Γ (max i j) p (.sigma i j a b)) (t : Has Γ (max i j) q (.sigma i j a b))
    (l : Proves Γ (.eq i (.fst i j p) (.fst i j q)))
    (r : Proves Γ (.eq j (.snd i j p) (.snd i j q))) : Proves Γ (.eq (max i j) p q) :=
  ofStatement (Derivation.pairExt s.compile t.compile l.statement r.statement)

def setExt (l : Proves Γ (.incl i a b)) (r : Proves Γ (.incl i b a)) :
    Proves Γ (.eq i a b) :=
  ofStatement (Derivation.reflectEq l.inclusion r.inclusion)

def decodeEq (e : Proves Γ (.eq (i+1) c d)) : Proves Γ (.eq i (.el i c) (.el i d)) :=
  ofStatement (Derivation.decodeEq e.statement)

theorem code_ext_iff (l : Has Γ (i+1) c (.univ i)) (r : Has Γ (i+1) d (.univ i)) :
    Nonempty (Proves Γ (.eq (i+1) c d)) ↔ Nonempty (Proves Γ (.eq i (.el i c) (.el i d))) :=
  ⟨fun ⟨h⟩ => ⟨h.decodeEq⟩,fun ⟨e⟩ => ⟨.codeExt l r e⟩⟩

def universeCode (w : Γ.Ok) (i : Nat) : Has Γ (i+2) (.code (.univ i)) (.univ (i+1)) :=
  .code w (valid_universe _ _)

def piCode (w : Γ.Ok) (s : Γ.Form i a) (h : Family Γ i j b) :
    Has Γ (max i j + 2) (.code (.pi i j a b)) (.univ (max i j + 1)) :=
  .code w (valid_pi _ _ s h)

def sigmaCode (w : Γ.Ok) (s : Γ.Form i a) (h : Family Γ i j b) :
    Has Γ (max i j + 1) (.code (.sigma i j a b)) (.univ (max i j)) :=
  .code w (valid_sum _ _ s h)

def promoteCode (n : Nat) (u : Has Γ (i+1) c (.univ i)) :
    Has Γ (i+n+1) (.code (.promote i n (.el i c))) (.univ (i+n)) :=
  .code u.valid.1 ((Promotion.iterate i n).valid_send (valid_decode u.valid.2.1))

def powerIntro (d : Proves Γ (.incl i b a)) : Has Γ (i+1) (.code b) (.power i a) :=
  .widen (.name (Derivation.boxed d.valid.1 d.inclusion.src)) (.subset d.inclusion.powerIn)

def powerCode (s : Γ.Form i a) (t : Has Γ (i+1) c (.power i a)) :
    Has Γ (i+1) c (.univ i) :=
  .widen t (.subset (Derivation.powerUniverse t.valid.1 s))

theorem cumulative (n : Nat) :
    Nonempty (Proves Γ (.incl (i+n) (.promote i n a) (.promote i n b))) ↔
      Nonempty (Proves Γ (.incl i a b)) := by
  rw [inclusion_iff,inclusion_iff]
  exact Derivation.cumulative_iff (.iterate i n)

end Tarski.Has
end ProofSTT.Foundation.Hierarchy
