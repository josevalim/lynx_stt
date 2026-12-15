import ProofSTT.Algebra.Proofs

/-!
A type R on pairs presents a family by its rows. A type Y presents a subset
by its diagonal. The witness for Cantor is the complement of R. The explicit
certificate proves the stronger fact that the diagonal and row x differ at x.
-/
namespace ProofSTT.Algebra.Cantor
open Ty

def row (R : SetV) (x : Val) : SetV := fun v => R (.cons x v)
def diag (Y : SetV) : SetV := fun x => Y (.cons x x)

def graph (F : Val → SetV) : SetV
  | .cons x y => F x y
  | _ => False

theorem row_graph (F : Val → SetV) (x : Val) : row (graph F) x = F x := rfl
theorem diag_onto (A : SetV) : diag (graph (fun _ => A)) = A := rfl

def disagree (r y x : T) : T :=
  let p := T.prod x x
  T.imp (T.eqv (.meet p r) (.meet p y)) .bot

def statement : T :=
  .all (T.ex (T.every T.top (disagree (.var 2) (.var 1) (.var 0))))

def proof : List Rule :=
  let x := T.var 0
  let r := T.var 1
  let p := T.prod x x
  let a := T.meet p r
  let b := T.meet p (.neg r)
  [.allR,.exR (.neg (.var 0)),.allR,.intro,.intro,
   .cut a b,.read,.bool 24,.cut b a,.read,.bool 48,
   .cut p .bot,.bool 48,
   .cut T.top (T.inc p .bot),.reflect p .bot,.hyp 0,
   .cut T.top p.single,.paired x x,.bool 128,.bool 128,.bool 24]

def certificate : Certificate := ⟨T.top,statement,proof⟩

private theorem restricted (A B : SetV) (x : Val) :
    one x ⋒ A = one x ⋒ B ↔ (A x ↔ B x) := by
  constructor
  · intro h
    exact ⟨fun a => (show (one x ⋒ B) x by rw [← h]; exact ⟨rfl,a⟩).2,
      fun b => (show (one x ⋒ A) x by rw [h]; exact ⟨rfl,b⟩).2⟩
  · intro h
    exact Ty.ext (by rintro _ ⟨rfl,a⟩; exact ⟨rfl,h.mp a⟩)
      (by rintro _ ⟨rfl,b⟩; exact ⟨rfl,h.mpr b⟩)

theorem meaning (ρ : Model) (v : Val) :
    statement.den ρ v ↔ ∀ R : SetV, ∃ Y : SetV, ∀ x, ¬ (row R x x ↔ diag Y x) := by
  simp only [statement,T.den_all,T.den_ex,T.den_every,T.den_top,any,true_implies,
    disagree,T.den_imp,T.den_eqv,T.den_bot,empty]
  apply forall_congr'
  intro R
  apply exists_congr
  intro Y
  apply forall_congr'
  intro x
  change (pair (one x) (one x) ⋒ R = pair (one x) (one x) ⋒ Y → False) ↔ _
  rw [T.pair_one, restricted]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem checked : certificate.check = true := by decide +kernel

/-- Obtained by applying kernel soundness to the actual certificate. -/
theorem cantor (F : Val → SetV) : ∃ A : SetV, ∀ x, F x ≠ A := by
  let ρ : Model := fun _ => empty
  have h : statement.den ρ .nil := Certificate.sound checked ρ .nil (fun k => k)
  obtain ⟨Y,u⟩ := (meaning ρ .nil).mp h (graph F)
  refine ⟨diag Y,fun x e => u x ?_⟩
  rw [row_graph,e]

/-- No selection of codes in Val, even using a noncomputable decoding
relation, can present the whole type quantifier faithfully. -/
theorem no_complete_codes (C R : SetV) :
    ¬ ∀ A : SetV, ∃ c, C c ∧ row R c = A := by
  obtain ⟨A,h⟩ := cantor (row R)
  intro k
  obtain ⟨c,_,e⟩ := k A
  exact h c e

end ProofSTT.Algebra.Cantor
