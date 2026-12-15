import ProofSTT.Foundation.Hierarchy.Recursor.Sharing

/-!
Rows in a relation from numbers to rank-j values. Each row, even
in a relation with many results, is generated from singleton points.
`out` and `emit` use only products, indexed union and derived logic.
-/
namespace ProofSTT.Foundation.Hierarchy.Recursor
open Term Higher Higher.Peano Derivation

abbrev rank (j : Nat) := max 0 j
abbrev left (j : Nat) := Promotion.left 0 j
abbrev right (j : Nat) := Promotion.right 0 j

def row (j : Nat) (x y : Term) := Mixed.pack (left j) (right j) x y
def emit (j : Nat) (x a : Term) := Term.iUnion j a (row j x.up (.var 0))
def test (j : Nat) (g x : Term) := inc (rank j) (row j x.up (.var 0)) g.up
def out (j : Nat) (g x : Term) := collect j (test j g x)

variable {j : Nat} {Γ : Scope} {Δ : Context} {x y a b g : Term}

theorem valid_row (s : x.valid Γ 0) (t : y.valid Γ j) : (row j x y).valid Γ (rank j) :=
  Mixed.valid_pack _ _ s t

theorem valid_emit (s : x.valid Γ 0) (t : a.valid Γ j) : (emit j x a).valid Γ (rank j) :=
  valid_union t (valid_row (valid_up s _) (valid_here ..))

theorem valid_test (v : g.valid Γ (rank j)) (s : x.valid Γ 0) :
    (test j g x).valid (j::Γ) 0 :=
  valid_inc (valid_row (valid_up s _) (valid_here ..)) (valid_up v _)

theorem valid_out (v : g.valid Γ (rank j)) (s : x.valid Γ 0) : (out j g x).valid Γ j :=
  valid_collect (valid_test v s)

section
variable (j : Nat) (σ : Nat → Term) (g x y a : Term)

theorem bind_row : (row j x y).bind σ = row j (x.bind σ) (y.bind σ) :=
  Mixed.bind_pack ..

theorem up_row : (row j x y).up = row j x.up y.up := by
  simpa only [Term.up,← bind_rename,bind_id] using bind_row j (Term.var ∘ Nat.succ) x y

theorem bind_emit : (emit j x a).bind σ = emit j (x.bind σ) (a.bind σ) := by
  simp only [emit,Term.bind,bind_row,bind_up]; rfl

theorem up_emit : (emit j x a).up = emit j x.up a.up := by
  simpa only [Term.up,← bind_rename,bind_id] using bind_emit j (Term.var ∘ Nat.succ) x a

theorem inst_test : (test j g x).inst y = inc (rank j) (row j x y) g := by
  simp only [test,inst,bind_inc,bind_row]
  change inc _ (row j (x.up.inst y) y) (g.up.inst y) = _
  rw [inst_up,inst_up]

theorem bind_out : (out j g x).bind σ = out j (g.bind σ) (x.bind σ) := by
  simp only [out,bind_collect,test,bind_inc,bind_row,bind_up]; rfl

theorem up_out : (out j g x).up = out j g.up x.up := by
  simpa only [Term.up,← bind_rename,bind_id] using bind_out j (Term.var ∘ Nat.succ) g x

end

def point (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single j y)) :
    Proof Γ Δ (single (rank j) (row j x y)) :=
  let u := typing s (Derivation.top s.ctx (valid_of_single s.dst))
  let v := typing t (Derivation.top t.ctx (valid_of_single t.dst))
  (pairIn (b := Term.top) rfl u v).projectL

def emitIn (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single j y)) (d : Derivation Γ Δ j y a) :
    Derivation Γ Δ (rank j) (row j x y) (emit j x a) := by
  have v := valid_of_single s.dst
  apply unionR (valid_row (valid_up v _) (valid_here ..)) t d
  rw [inst,bind_row]
  change Derivation _ _ _ _ (row j (x.up.inst y) y)
  rw [inst_up]
  exact refl d.ctx (valid_row v d.src)

def outIn (v : g.valid Γ (rank j)) (s : x.valid Γ 0) (t : Proof Γ Δ (single j y))
    (d : Derivation Γ Δ (rank j) (row j x y) g) : Derivation Γ Δ j y (out j g x) :=
  collectR (valid_test v s) t (d.reflect.convert rfl (inst_test ..).symm)

def outElim (v : g.valid Γ (rank j)) (s : x.valid Γ 0) (t : Proof Γ Δ (single j y))
    (d : Derivation Γ Δ j y (out j g x)) : Derivation Γ Δ (rank j) (row j x y) g :=
  read ((extract (valid_test v s) t d).convert rfl (inst_test ..))

def injective (s : Proof Γ Δ (single 0 x)) (t : Proof Γ Δ (single j y))
    (u : Proof Γ Δ (single 0 a)) (v : Proof Γ Δ (single j b))
    (e : Proof Γ Δ (eqv (rank j) (row j x y) (row j a b))) :
    Proof Γ Δ (.meet (eqv 0 x a) (eqv j y b)) := by
  let l := pairBeta s t
  let r := pairBeta u v
  have p := eqlCongr (Mixed.valid_first (left j) (valid_here ..)) e
  have q := eqlCongr (Mixed.valid_second (right j) (valid_here ..)) e
  simp only [inst,Mixed.bind_first,Mixed.bind_second,Term.bind] at p q
  exact ((l.projectL.flipped.link p).link r.projectL).both ((l.projectR.flipped.link q).link r.projectR)

end ProofSTT.Foundation.Hierarchy.Recursor
