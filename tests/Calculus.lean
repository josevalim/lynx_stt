import ProofSTT.Foundation.Universe.Calculus.Export

/-! Regression tests for impredicative products and proof erasure.
The checker only sees ordinary universe certificates. -/
open ProofSTT.Foundation ProofSTT.Foundation.Universe
open ProofSTT.Ty
open Omega (Term typed)
open Omega.Term (top truth every imp)
open Calculus Calculus.Examples

universe u

example (ρ : Env.{u}) (i j) :
    holds ρ (Sorts.hasSort (Sorts.sort i) j) ↔ i < j ∧ Supports.{u} i := Sorts.formation ρ i j

example (ρ : Env.{u}) (i) : ¬holds ρ (Sorts.hasSort (Sorts.sort i) i) := by
  simp [Sorts.formation]

example (ρ : Env.{u}) : eval ρ (Sorts.sort 0) = eval ρ (.join (.box .bot) (.box truth)) :=
  Sorts.prop_codes ρ

example (ρ : Env.{u}) :
    holds ρ (typed truth (Sorts.productAt 0 top truth)) ∧ eval ρ (piTy top truth) = ProofSTT.Ty.empty :=
  Sorts.strict ρ

example {ρ : Env.{u}} {a x y : Term} (d : holds ρ (typed x a)) (e : holds ρ (typed y a)) :
    holds ρ (Sorts.leibniz a x y) ↔ holds ρ (identity x y) ∨ ¬IsSmall (eval ρ a) :=
  Sorts.leibniz_exact d e

example {ρ : Env.{u}} {a b : Term} (v : Sorts.Under ρ a (Sorts.hasSort b 0)) :
    holds ρ (Sorts.isIso (every a b) (piTy a b) (Sorts.pack a b) (Sorts.forget a b)) ↔
      holds ρ (imp (every a b) (small a)) := Sorts.iso_iff v

example (ρ : Env.{u}) (a : Term) :
    (∃ r : Term, ∀ v, eval ρ a v → eval ρ (r.inst truth) = one v) ↔
      ∀ v w, eval ρ a v → eval ρ a w → v = w := Sorts.recover_iff ρ a

example (ρ : Env.{u}) (i h : Nat) (k : i ≤ h) (s : Supports.{u} h) :
    holds ρ (typed (idTerm i).term (idType i).el) :=
  (polyId k).closed s ρ

example (h : Nat) (s : Supports.{u} h) (t : E) : ¬Nonempty (Deriv h [] (.typed t .void)) :=
  Deriv.consistent s t

-- The out-of-scope body disappears in the target. No source typing tree can supply it.
def bad : E := .lam 0 .void (.var 1)
example : bad.term = truth := rfl
example (h a) : ¬Nonempty (Deriv h [] (.typed bad a)) := by
  rintro ⟨d⟩
  have wrong : bad.scopedAt 0 := (d.scoped trivial).1
  cases wrong

example (t b x y : E) : (t.inst (b.inst x)).term = t.term.inst (b.term.inst x.term) ∧
    b.shift.inst y = b := by simp [E.term_inst]

def main : IO Unit := do
  for (name,c) in Calculus.Export.scripts do
    unless c.check do throw <| IO.userError s!"failed {name}"
    if ({ c with proof := [] } : Universe.Certificate).check then
      throw <| IO.userError s!"accepted {name} with missing proof"
  for i in [0,1,2] do
    let d := polyId (Nat.le_refl i)
    unless d.regular.1 == Sorts.imax (i+1) i && d.typeCert.check && d.certificate.check do
      throw <| IO.userError s!"polymorphic identity at sort {i}"
  for v in [ProofSTT.Val.nil,.atom "x",.closure (.var 1) [.nil]] do
    let k := proofMotive v
    let p := package v
    let f := forget v .nil
    for c in [k.typeCert,p.typeCert,f.typeCert,(idPoint v).typeCert,(unpack v).typeCert,
        k.certificate,p.certificate,f.certificate,(idPoint v).certificate,(unpack v).certificate,
        (forgetBeta v .nil).certificate] do
      unless c.check do throw <| IO.userError "dependent source regression"
  IO.println "Dependent source, sort formation, erasure and replay checked."
