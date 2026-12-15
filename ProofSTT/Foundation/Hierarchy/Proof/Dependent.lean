import ProofSTT.Foundation.Hierarchy.Proof.Height

/-! Uniform proof builders for all mixed-rank Π and Σ types. -/
namespace ProofSTT.Foundation.Hierarchy
open Term Mixed Promotion

variable {Γ : Scope} {Δ : Context} {i j : Nat} {a b p f t x y : Term}

namespace Derivation

theorem point (h : Proof Γ Δ (typed i x a)) : x.valid Γ i :=
  valid_of_single h.projectL.dst

theorem carrier (h : Proof Γ Δ (typed i x a)) : a.valid Γ i :=
  (of_valid_inc h.projectR.dst).2

def variable0 (w : Scoped (i::Γ) (extend Δ i a)) :
    Proof (i::Γ) (extend Δ i a) (typed i (.var 0) a.up) :=
  typing (fresh w) (bound w)

def abstraction (s : Proof (i::Γ) (extend Δ i a) (single j t))
    (p : Derivation (i::Γ) (extend Δ i a) j t b) :
    Derivation Γ Δ (max i j + 1) (lam (Promotion.left i j) (Promotion.right i j) a t)
      (pi (Promotion.left i j) (Promotion.right i j) a b) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  two (.map i j (.intro a b t)) s p
    (p.ctx.parent.goal (valid_lam u v p.ctx.domain p.src) (valid_pi u v p.ctx.domain p.dst))
    (by simp [Rule.step,MapRule.step,MapRule.expand,height_pi])

def lambda (p : Proof (i::Γ) (extend Δ i a) (typed j t b)) :
    Proof Γ Δ (typed (max i j + 1) (lam (Promotion.left i j) (Promotion.right i j) a t)
      (pi (Promotion.left i j) (Promotion.right i j) a b)) :=
  typing (boxed p.ctx.parent (valid_sum _ _ p.ctx.domain p.point))
    (abstraction p.projectL p.projectR.read)

def application (h : b.valid (i::Γ) j)
    (s : Proof Γ Δ (typed (max i j + 1) f (pi (Promotion.left i j) (Promotion.right i j) a b)))
    (m : Proof Γ Δ (typed i x a)) :
    Proof Γ Δ (typed j (app (Promotion.left i j) (Promotion.right i j) f x) (b.inst x)) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let guard := Nat.le_trans (height_app u v f x) (height_typed j _ (b.inst x))
  two (.map i j (.apply a b f x)) s m
    (s.ctx.goal rfl (valid_typed (valid_app u v s.point m.point) (valid_inst h m.point)))
    (by simp [Rule.step,MapRule.step,MapRule.expand,h]; exact guard)

def beta (h : t.valid (i::Γ) j) (s : Proof Γ Δ (typed i x a)) :
    Proof Γ Δ (eqv j (app (Promotion.left i j) (Promotion.right i j)
      (lam (Promotion.left i j) (Promotion.right i j) a t) x) (t.inst x)) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let guard := Nat.le_trans (height_app u v (lam u v a t) x) (height_eqv j _ (t.inst x))
  one (.map i j (.beta a t x)) s (s.ctx.goal rfl (valid_eqv
      (valid_app u v (valid_lam u v s.carrier h) s.point) (valid_inst h s.point)))
    (by simp [Rule.step,MapRule.step,MapRule.expand,h]; exact guard)

def eta (h : a.valid Γ i)
    (s : Proof Γ Δ (typed (max i j + 1) f (pi (Promotion.left i j) (Promotion.right i j) a b))) :
    Proof Γ Δ (eqv (max i j + 1)
      (lam (Promotion.left i j) (Promotion.right i j) a
        (app (Promotion.left i j) (Promotion.right i j) f.up (.var 0))) f) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let guard := Nat.le_trans (height_lam u v a (app u v f.up (.var 0))) (height_eqv (max i j + 1) _ f)
  one (.map i j (.eta a b f)) s (s.ctx.goal rfl (valid_eqv
      (valid_lam u v h (valid_app u v (valid_up s.point i) (valid_here ..))) s.point))
    (by simp [Rule.step,MapRule.step,MapRule.expand]; exact guard)

def pairIn (h : b.valid (i::Γ) j) (l : Proof Γ Δ (typed i x a))
    (r : Proof Γ Δ (typed j y (b.inst x))) :
    Proof Γ Δ (typed (max i j) (pack (Promotion.left i j) (Promotion.right i j) x y)
      (sum (Promotion.left i j) (Promotion.right i j) a b)) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let guard := Nat.le_trans (height_pack u v x y) (height_typed (max i j) _ (sum u v a b))
  two (.pair i j (.intro a b x y)) l r (l.ctx.goal rfl
    (valid_typed (valid_pack u v l.point r.point) (valid_sum u v l.carrier h)))
    (by simp [Rule.step,PairRule.step,PairRule.expand,h]; exact guard)

def pairOut (d : a.valid Γ i) (h : b.valid (i::Γ) j)
    (s : Proof Γ Δ (typed (max i j) p (sum (Promotion.left i j) (Promotion.right i j) a b))) :
    Proof Γ Δ (.meet (typed i (first (Promotion.left i j) p) a)
      (typed j (second (Promotion.right i j) p) (b.inst (first (Promotion.left i j) p)))) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let k := valid_first u s.point
  one (.pair i j (.elim a b p)) s (s.ctx.goal rfl (valid_meet
    (valid_typed k d) (valid_typed (valid_second v s.point) (valid_inst h k))))
    (by simp [Rule.step,PairRule.step,PairRule.expand,h,height_projections])

def pairBeta (l : Proof Γ Δ (single i x)) (r : Proof Γ Δ (single j y)) :
    Proof Γ Δ (.meet
      (eqv i (first (Promotion.left i j) (pack (Promotion.left i j) (Promotion.right i j) x y)) x)
      (eqv j (second (Promotion.right i j) (pack (Promotion.left i j) (Promotion.right i j) x y)) y)) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let k := valid_pack u v (valid_of_single l.dst) (valid_of_single r.dst)
  two (.pair i j (.beta x y)) l r (l.ctx.goal rfl (valid_meet
    (valid_eqv (valid_first u k) (valid_of_single l.dst))
    (valid_eqv (valid_second v k) (valid_of_single r.dst))))
    (by simp [Rule.step,PairRule.step,PairRule.expand,height_beta])

def pairEta
    (s : Proof Γ Δ (typed (max i j) p (sum (Promotion.left i j) (Promotion.right i j) a b))) :
    Proof Γ Δ (eqv (max i j) (pack (Promotion.left i j) (Promotion.right i j)
      (first (Promotion.left i j) p) (second (Promotion.right i j) p)) p) :=
  let u := Promotion.left i j
  let v := Promotion.right i j
  let guard := Nat.le_trans (height_pack u v (first u p) (second v p)) (height_eqv (max i j) _ p)
  one (.pair i j (.eta a b p)) s (s.ctx.goal rfl (valid_eqv
    (valid_pack u v (valid_first u s.point) (valid_second v s.point)) s.point))
    (by simp [Rule.step,PairRule.step,PairRule.expand]; exact guard)

end Derivation
end ProofSTT.Foundation.Hierarchy
