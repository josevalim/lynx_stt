import ProofSTT.Foundation.Hierarchy.Proof.Variance

/-! Introduction and elimination of definable comprehensions at any
rank. The elimination proof handles a nonempty witness in the difference
of two types by transporting the selector along singleton equality. -/
namespace ProofSTT.Foundation.Hierarchy
open Term

theorem Term.up_collect (i : Nat) (p : Term) : (collect i p).up = collect i p.under := by
  change iUnion i top ((select p (.var 0)).rename (T.liftRen Nat.succ)) = _
  rfl

namespace Derivation
variable {Γ : Scope} {Δ : Context} {i : Nat} {p x : Term}

def collectR (h : p.valid (i::Γ) 0) (s : Proof Γ Δ (single i x)) (u : Proof Γ Δ (p.inst x)) :
    Derivation Γ Δ i x (collect i p) :=
  let v := valid_of_single s.dst
  unionR (valid_select h (valid_here ..)) s (top s.ctx v)
    ((selectR u v).convert rfl (inst_select p (.var 0) x).symm)

private theorem subst1 (p : Term) : p.under.under.inst (.var 1) = p.up :=
  (inst_shift p.under (.var 0)).trans (congrArg Term.up (here p))

private theorem subst2 (p x : Term) : p.under.under.inst x.up.up = (p.inst x).up.up :=
  (inst_shift p.under x.up).trans (congrArg Term.up (inst_shift p x))

def collectAway (h : p.valid (i::Γ) 0) (s : Proof Γ Δ (single i x))
    (no : Proof Γ Δ (notP (p.inst x))) : Derivation Γ Δ i (collect i p) (.neg x) := by
  let c := s.both no
  let w := c.ctx.cons c.src c.dst
  let m := (w.extend (a := Term.top) (i := i) rfl).extend (valid_meet (a := truth) rfl h)
  let z := Term.var 1
  let y := x.up.up
  let sz := valid_up (valid_here Γ i) 0
  let sy := valid_up (valid_up (valid_of_single s.dst) i) 0
  let k := m.cons sz sy
  let d : Derivation _ _ i z y := hyp k 0
  let a : Proof _ _ (single i z) := hyp k 3
  let b : Proof _ _ (.meet (single i y) (notP (p.inst x).up.up)) :=
    hyp k 5 (by simp only [y,← up_single]; rfl)
  let pr : Proof _ _ (single 0 (.var 0)) := hyp k 1
  let r : Derivation _ _ 0 (.var 0) (.meet truth p.up) := hyp k 2
  let pz := ((unique (literal k .nil) pr r.projectL).trans r).projectR
  let body := valid_under_at (valid_under_at h i) 0
  let atY := (replace body d (unique b.projectL a d)).convert (subst1 p) (subst2 p x)
  let e := (pz.trans atY).contradiction b.projectR.projectR
  let yes := empty (literal k .nil) e sz (d := .neg y) sy
  let n := m.extend (valid_diff sz sy)
  let j : Proof _ _ (single i z.up) := hyp n 4
  let away := (unique j (fresh n) (bound n).projectL).trans (bound n).projectR
  exact cut c (unionL (unionL (split yes away)))

def extract (h : p.valid (i::Γ) 0) (s : Proof Γ Δ (single i x))
    (m : Derivation Γ Δ i x (collect i p)) : Proof Γ Δ (p.inst x) := by
  let c := s.both m.reflect
  let w := c.ctx.cons c.src c.dst
  let v := valid_inst h m.src
  let r := w.extend (valid_diff (a := truth) rfl v)
  let old : Proof _ _ (.meet (single i x.up) (inc i x.up (collect i p).up)) :=
    hyp r 2 (by rw [← up_single]; rfl)
  let n := (negative r).convert rfl (congrArg notP (inst_shift p x).symm)
  let away := collectAway (valid_under_at h 0) old.projectL n
  let q := old.projectR.read.trans away
  let bad := (refl r q.src).contradiction q
  exact cut c (split (hyp (w.cons (a := truth) rfl v) 0)
    (empty old.projectL bad rfl (valid_up v _)))

end Derivation
end ProofSTT.Foundation.Hierarchy
