import ProofSTT.Foundation.Hierarchy.Proof.Naturality

/-! Case analysis on singletons. Both constructions produce streams of
existing ranked inclusion rules. A fresh counterexample in a singleton
must itself denote that singleton. -/
namespace ProofSTT.Foundation.Hierarchy.Derivation
open Term

variable {Γ : Scope} {Δ : Context} {i : Nat} {a b x : Term}

def missing (s : Proof Γ Δ (single i x)) (h : a.valid Γ i) :
    Derivation (i::Γ) (extend (⟨0,truth,single i x⟩ :: Δ) i (diff x a)) i x.up (.neg a.up) := by
  let w := (s.ctx.cons s.src s.dst).extend (valid_diff (valid_of_single s.dst) h)
  have old : Proof _ _ (single i x.up) := hyp w 2 (by rw [← up_single]; rfl)
  exact (unique old (fresh w) (bound w).projectL).trans (bound w).projectR

def pointCase (s : Proof Γ Δ (single i x)) (h : a.valid Γ i)
    (yes : Derivation Γ (⟨i,x,a⟩ :: ⟨0,truth,single i x⟩ :: Δ) i x b) :
    Derivation Γ Δ i x (.join (.neg a) b) :=
  cut s (split (yes.inr h) ((missing s h).inl (valid_up yes.dst i)))

def eliminateLeft (d : Derivation Γ Δ i a (.join (.neg a) b)) :
    Derivation Γ Δ i a b := by
  have v : b.valid Γ i := (Bool.and_eq_true_iff.mp d.dst).2
  let w := d.ctx.cons d.src d.dst
  apply cut d
  apply split (hyp (w.cons d.src v) 0)
  let e := w.extend (valid_diff d.src v)
  have fact : Derivation (i::Γ) _ i a.up (.join (.neg a.up) b.up) := hyp e 2
  have bad := (bound e).projectL.trans fact
  have no := bad.trans (casesOnJoin (bound e).projectL.neg (bound e).projectR.disjoint)
  exact empty (fresh e) ((refl e (valid_here ..)).contradiction no) (valid_up d.src _) (valid_up v _)

end ProofSTT.Foundation.Hierarchy.Derivation
