import ProofSTT.Foundation.Hierarchy.Recursor.Intro

/-!
Case analysis on an emitted row. At a fixed input x and result y,
a set of rows is compatible with b if every occurrence of (x,y)
implies y ∈ b. This property distributes over either kind of union.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

def allows (j : Nat) (x y b : Term) :=
  Term.join (.neg (row j x y)) (select (inc j y b) Term.top)

theorem up_allows (j x y b) : (allows j x y b).up = allows j x.up y.up b.up := by
  change Term.join (.neg (row j x y).up) (select (inc j y b) Term.top).up = _
  rw [up_row,up_select]; rfl

variable {Γ : Scope} {Δ : Context} {j i : Nat} {s z x y g a b c : Term}

def later (u : Proof Γ Δ (single i x)) (h : a.valid Γ j) :
    Proof (j::Γ) (extend Δ j a) (single i x.up) := (u.weaken h).convert rfl (up_single ..)

def consume (u : Proof Γ Δ (single 0 x)) (v : Proof Γ Δ (single j y))
    (p : Derivation Γ Δ (rank j) (row j x y) g)
    (d : Derivation Γ Δ (rank j) g (allows j x y b)) :
    Derivation Γ Δ j y b :=
  read (fromSelection (point u v) (eliminateLeft (p.trans d)))

def rowCase (u : Proof Γ Δ (single 0 x)) (v : Proof Γ Δ (single j y))
    (m : Proof Γ Δ (single 0 a)) (r : Proof Γ Δ (typed j z c))
    (f : Proof Γ Δ (imp (eqv 0 a x) (inc j c b))) :
    Derivation Γ Δ (rank j) (row j a z) (allows j x y b) := by
  let l := point m r.projectL
  let q := point u v
  let h := valid_of_single q.dst
  apply pointCase l h
  let t := valid_of_single l.dst
  let w := (r.ctx.cons l.src l.dst).cons t h
  let ext := fun {i a b} (d : Derivation Γ Δ i a b) =>
    (d.insert l.src l.dst).insert t h
  have ab : Derivation _ _ (rank j) (row j a z) (row j x y) := hyp w 0
  have eq := reflectEq ab (unique (ext q) (hyp w 1) ab)
  let parts := injective (ext m) (ext r.projectL) (ext u) (ext v) eq
  exact parts.usingFact fun fact =>
    let ab' := (((ext f).alongside fact).mp fact.projectL).read
    let yb := (fact.projectR.projectR.read.trans ((ext r.projectR.read).alongside fact)).trans ab'
    (Derivation.top fact.ctx t).trans (selectR yb.reflect rfl)

def emitCase (u : Proof Γ Δ (single 0 x)) (v : Proof Γ Δ (single j y))
    (m : Proof Γ Δ (single 0 a)) (r : c.valid Γ j)
    (f : Proof Γ Δ (imp (eqv 0 a x) (inc j c b))) :
    Derivation Γ Δ (rank j) (emit j a c) (allows j x y b) := by
  apply unionL
  rw [up_allows]
  exact rowCase (later u r) (later v r) (later m r) (variable0 (u.ctx.extend r)) (f.weaken r)

abbrev branchCtx (Δ : Context) (j : Nat) (g : Term) :=
  extend (extend Δ 0 numbers) j (out j g.up (.var 0))

def advanceCase (u : Proof Γ Δ (single 0 x)) (v : Proof Γ Δ (single j y))
    (h : s.valid (j::0::Γ) j) (k : g.valid Γ (rank j))
    (f : Proof (j::0::Γ) (branchCtx Δ j g)
      (imp (eqv 0 (successor (.var 1)) x.up.up) (inc j s b.up.up))) :
    Derivation Γ Δ (rank j) (advance j g s) (allows j x y b) := by
  let p := numbersValid Γ
  let q := valid_out (valid_up k 0) (valid_here ..)
  apply unionL
  apply unionL
  rw [up_allows,up_allows]
  let input := Peano.succ (variable0 (u.ctx.extend p))
  exact emitCase (later (later u p) q) (later (later v p) q) (later input.projectL q) h f

end ProofSTT.Foundation.Hierarchy.Recursor
