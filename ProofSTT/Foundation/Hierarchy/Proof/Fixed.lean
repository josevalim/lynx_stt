import ProofSTT.Foundation.Hierarchy.Proof.Variance

/-! No fixed-point instructions. Instantiating a quantified type proves
leastness. Both computed positivity and user proofs of monotonicity can
supply the hypothesis for folding, unfolding and structural induction. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

namespace Term

private theorem next_test {r : Nat → Nat} {i j} (q : ∀ k, r k = j ↔ k = i) :
    ∀ k, T.liftRen r k = j+1 ↔ k = i+1 := by
  intro k; cases k <;> simp [T.liftRen,push,q]

theorem independent_rename (t : Term) {i j : Nat} {r : Nat → Nat}
    (h : ∀ k, r k = j ↔ k = i) : (t.rename r).independent j = t.independent i := by
  induction t generalizing i j r <;> simp only [rename,independent]
  case var => apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne,ne_eq,h]
  case iUnion _ _ _ l m => rw [l h,m (next_test h)]
  case all _ _ l => exact l (next_test h)
  all_goals first | rfl | (rename_i l m; rw [l h,m h]) | (rename_i l; exact l h)

theorem variance_rename (t : Term) (p : Bool) {i j : Nat} {r : Nat → Nat}
    (h : ∀ k, r k = j ↔ k = i) : (t.rename r).variance j p = t.variance i p := by
  induction t generalizing p i j r <;> simp only [rename,variance]
  case var => apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,h]
  case iUnion _ _ _ l m => rw [l _ h,m _ (next_test h)]
  case all _ _ l => exact l _ (next_test h)
  case neg _ l => exact l _ h
  case box a _ => exact independent_rename a h
  all_goals first | rfl | (rename_i l m; rw [l _ h,m _ h])

theorem positive_under (t : Term) : t.under.positive = t.positive :=
  variance_rename t true (by intro k; cases k <;> simp [T.liftRen,push])

theorem up_mu (i : Nat) (t : Term) : (mu i t).up = mu i t.under := rfl
theorem up_increasing (i : Nat) (b : Term) : (increasing i b).up = increasing i b.under := by
  let r := T.liftRen (T.liftRen Nat.succ)
  have f : b.up.rename r = b.under.up := by
    simp only [up,under,rename_comp]; rfl
  have g : b.under.rename r = b.under.under := by
    simp only [under,rename_comp]
    congr 1
    funext j; cases j <;> rfl
  change everyType i (everyType i (imp (inc i (.var 1) (.var 0))
    (inc i (b.up.rename r) (b.under.rename r)))) = _
  rw [f,g]; rfl

end Term

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b x y t inv : Term}

def applyIncreasing (h : Proof Γ Δ (Term.increasing i t)) (u : Derivation Γ Δ i x y) :
    Derivation Γ Δ i (t.inst x) (t.inst y) := by
  let v := h.instantiate u.src
  change Proof Γ Δ (everyType i (imp (inc i x.up (.var 0))
    (inc i (t.up.bind (liftSub (push x Term.var))) (t.under.bind (liftSub (push x Term.var)))))) at v
  rw [bind_up,inst_under] at v
  let k := v.instantiate u.dst
  change Proof Γ Δ (imp (inc i (x.up.inst y) y) (inc i ((t.inst x).up.inst y) (t.inst y))) at k
  exact read ((k.convert rfl (by rw [inst_up,inst_up])).mp u.reflect)

def exclude (h : Derivation Γ Δ i Term.top a) (s : b.valid Γ i) :
    Derivation Γ Δ i (.neg a) b :=
  let v := refl h.ctx (a := .neg a) h.dst
  ((both (top h.ctx v.src) v).trans h.contra).trans (bot h.ctx s)

def least (s : t.valid (i::Γ) i) (h : Derivation Γ Δ i (t.inst inv) inv) :
    Derivation Γ Δ i (mu i t) inv := by
  let v := valid_mu s
  apply allL (b := .join (.neg (select (inc i t (.var 0)) Term.top)) (.var 0)) v h.dst
  exact casesOnJoin (exclude (selectR h.reflect rfl) h.dst) (refl h.ctx h.dst)

/-- An actual counterexample rules out the antecedent even inside
the additional proof selector. -/
def guardIntro (p : Derivation Γ (⟨i,x,y⟩::Δ) j a b) :
    Derivation Γ Δ j a (.join (.neg (select (inc i x y) Term.top)) b) := by
  let w := p.ctx.tail
  let sx := p.ctx.head.1
  let sy := p.ctx.head.2
  let sel := valid_select (valid_inc sx sy) (i := j) (a := Term.top) rfl
  apply split (p.inr (c := .neg (select (inc i x y) Term.top)) sel)
  let m := w.extend (valid_diff sx sy)
  let q := m.extend (valid_meet (a := truth) rfl
    (valid_inc (valid_up sx _) (valid_up sy _)))
  let s : Proof _ _ (single i (.var 1)) := hyp q 2
  let u : Derivation _ _ i (.var 1) (diff x.up.up y.up.up) := hyp q 3
  let no := (squashIntro s u).contradiction (selected q).projectR
  let e := empty (literal q .nil) no (a := truth) (c := Term.top)
    (j := j) (d := (Term.neg a.up).up) rfl (valid_up (valid_up p.src _) _)
  exact (disjoint (unionL (c := .neg a.up) e)).inl (valid_up p.dst i)

private def foldUsing (w : Scoped Γ Δ) (s : t.valid (i::Γ) i)
    (move : let E := ⟨i,t,.var 0⟩::liftCtx Δ
            Derivation (i::Γ) E i (mu i t.under) (.var 0) →
            Derivation (i::Γ) E i (t.under.inst (mu i t.under)) (t.under.inst (.var 0))) :
    Derivation Γ Δ i (t.inst (mu i t)) (mu i t) := by
  let v := (w.lift i).cons s (valid_here ..)
  let u : Derivation _ _ i t (.var 0) := hyp v 0
  let k := least (valid_under s i) (u.convert (here t).symm rfl)
  let q := (move k).convert (inst_shift t (mu i t)) (here t)
  exact allR (guardIntro (q.trans u))

def foldOf (s : t.valid (i::Γ) i) (h : Proof Γ Δ (Term.increasing i t)) :
    Derivation Γ Δ i (t.inst (mu i t)) (mu i t) :=
  cut h (foldUsing (h.ctx.cons h.src h.dst) s fun u =>
    applyIncreasing (hyp u.ctx 1 (by rw [← up_increasing]; rfl)) u)

def unrollOf (s : t.valid (i::Γ) i) (h : Proof Γ Δ (Term.increasing i t)) :
    Derivation Γ Δ i (mu i t) (t.inst (mu i t)) :=
  least s (applyIncreasing h (foldOf s h))

def inductionOf (s : t.valid (i::Γ) i) (h : Proof Γ Δ (Term.increasing i t))
    (step : Derivation Γ Δ i (t.inst (.meet (mu i t) inv)) inv) :
    Derivation Γ Δ i (mu i t) inv :=
  let v := (refl h.ctx (valid_mu s)).left step.dst
  (least s (((applyIncreasing h v).trans (foldOf s h)).both step)).projectR

def fold (w : Scoped Γ Δ) (s : t.valid (i::Γ) i) (h : t.positive := by decide) :
    Derivation Γ Δ i (t.inst (mu i t)) (mu i t) :=
  foldUsing w s (mono (valid_under s i) ((positive_under t).symm ▸ h))

def unroll (w : Scoped Γ Δ) (s : t.valid (i::Γ) i) (h : t.positive := by decide) :
    Derivation Γ Δ i (mu i t) (t.inst (mu i t)) :=
  least s (mono s h (fold w s h))

def induction (s : t.valid (i::Γ) i)
    (step : Derivation Γ Δ i (t.inst (.meet (mu i t) inv)) inv)
    (h : t.positive := by decide) : Derivation Γ Δ i (mu i t) inv :=
  let v := (refl step.ctx (valid_mu s)).left step.dst
  (least s (((mono s h v).trans (fold step.ctx s h)).both step)).projectR

end Derivation
end ProofSTT.Foundation.Hierarchy
