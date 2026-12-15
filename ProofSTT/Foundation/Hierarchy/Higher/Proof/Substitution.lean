import ProofSTT.Foundation.Hierarchy.Higher.Proof.Equations
import ProofSTT.Foundation.Hierarchy.Higher.Upper.Binding

/-! Typed parallel substitution in the finite-type language. Compilation
commutes with renaming and substitution as literal syntax, including
higher-order arguments, mixed ranks and arithmetical primitive graphs. -/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term

abbrev Subst (Γ Δ : List Kind) := ∀ {s}, Index Γ s → Form Δ s

def Subst.lift {Γ Δ} (s : Subst Γ Δ) (a : Kind) : Subst (a::Γ) (a::Δ)
  | _, .here => .var .here
  | _, .next i => (s i).up

def Subst.plug {Γ a} (x : Form Γ a) : Subst (a::Γ) Γ
  | _, .here => x
  | _, .next i => .var i

namespace Form

def subst {Γ Δ a} (s : Subst Γ Δ) : Form Γ a → Form Δ a
  | .var i => s i
  | .num n => .num n
  | .succ x => .succ (subst s x)
  | .plus x y => .plus (subst s x) (subst s y)
  | .times x y => .times (subst s x) (subst s y)
  | .absurd => .absurd
  | .implies p q => .implies (subst s p) (subst s q)
  | .equal x y => .equal (subst s x) (subst s y)
  | .every b p => .every b (subst (s.lift b) p)
  | .lam b p => .lam b (subst (s.lift b) p)
  | .app f x => .app (subst s f) (subst s x)

variable {Γ Δ : List Kind} {a b c : Kind}

def inst (t : Form (a::Γ) b) (x : Form Γ a) := subst (Subst.plug x) t
def under (t : Form (a::Γ) b) : Form (a::c::Γ) b :=
  t.rename (Ren.lift (fun i => .next i) a)

private theorem bind_decide (t : Term) (s : Nat → Term) :
    (decideP t).bind s = decideP (t.bind s) := by
  simp only [decideP,Term.bind,bind_select]; rfl

private theorem bind_every (i : Nat) (a p : Term) (s) :
    (Term.every i a p).bind s = Term.every i (a.bind s) (p.bind (liftSub s)) := rfl

theorem compile_rename (t : Form Γ a) (s : Ren Γ Δ) (r : Nat → Nat)
    (h : ∀ {k} (i : Index Γ k), (s i).pos = r i.pos) :
    (t.rename s).compile = t.compile.rename r := by
  have ext {Γ Δ} (s : Ren Γ Δ) (r : Nat → Nat)
      (h : ∀ {k} (i : Index Γ k), (s i).pos = r i.pos) (a : Kind) :
      ∀ {k} (i : Index (a::Γ) k), (s.lift a i).pos = T.liftRen r i.pos := by
    intro k i
    cases i with
    | here => rfl
    | next x => exact congrArg Nat.succ (h x)
  have lift (r : Nat → Nat) : liftSub (Term.var ∘ r) = Term.var ∘ T.liftRen r := by
    funext j; cases j <;> rfl
  suffices q : (t.rename s).compile = t.compile.bind (Term.var ∘ r) by
    rwa [← bind_rename,bind_id] at q
  induction t generalizing Δ r with
  | var i => exact congrArg Term.var (h i)
  | num | absurd => rfl
  | succ x k => rw [Form.rename,compile,compile,Term.bind,k _ _ h]; rfl
  | plus _ _ l m | times _ _ l m => rw [Form.rename,compile,compile,Peano.bind_prim,l _ _ h,m _ _ h]
  | app _ _ l m => rw [Form.rename,compile,compile,Mixed.bind_app,l _ _ h,m _ _ h]
  | implies _ _ l m =>
    rw [Form.rename,compile,compile,bind_decide,l _ _ h,m _ _ h]; rfl
  | equal _ _ l m =>
    rw [Form.rename,compile,compile,bind_decide,bind_eqv,l _ _ h,m _ _ h]
  | every a p ih =>
    rw [Form.rename,compile,compile,bind_decide,bind_every,bind_closed (a.sorted []),lift,
      ih _ _ (ext s r h a)]; rfl
  | lam a p ih =>
    rw [Form.rename,compile,compile,Mixed.bind_lam,bind_closed (a.sorted []),lift,
      ih _ _ (ext s r h a)]

theorem compile_up (t : Form Γ a) (b : Kind) :
    (t.up (b := b)).compile = t.compile.up := compile_rename t _ Nat.succ (fun _ => rfl)

theorem compile_under (t : Form (a::Γ) b) (c : Kind) :
    (t.under (c := c)).compile = t.compile.under :=
  compile_rename t _ (T.liftRen Nat.succ) (by intro k i; cases i <;> rfl)

theorem compile_subst (t : Form Γ a) (s : Subst Γ Δ) (r : Nat → Term)
    (h : ∀ {k} (i : Index Γ k), (s i).compile = r i.pos) :
    (t.subst s).compile = t.compile.bind r := by
  have upEq {Δ Γ} (s : Subst Γ Δ) (r : Nat → Term)
      (h : ∀ {k} (i : Index Γ k), (s i).compile = r i.pos)
      (a : Kind) :
      ∀ {k} (i : Index (a::Γ) k), (s.lift a i).compile = liftSub r i.pos := by
    intro k i
    cases i with
    | here => rfl
    | next x => exact (compile_up (s x) a).trans (congrArg Term.up (h x))
  induction t generalizing Δ r with
  | var i => exact h i
  | num | absurd => rfl
  | succ x k => rw [subst,compile,compile,Term.bind,k _ _ h]; rfl
  | plus _ _ l m | times _ _ l m => rw [subst,compile,compile,Peano.bind_prim,l _ _ h,m _ _ h]
  | app _ _ l m => rw [subst,compile,compile,Mixed.bind_app,l _ _ h,m _ _ h]
  | implies _ _ l m =>
    rw [subst,compile,compile,bind_decide,l _ _ h,m _ _ h]; rfl
  | equal _ _ l m =>
    rw [subst,compile,compile,bind_decide,bind_eqv,l _ _ h,m _ _ h]
  | every a p ih =>
    rw [subst,compile,compile,bind_decide,bind_every,bind_closed (a.sorted [])]
    rw [ih _ _ (upEq s r h a)]
    rfl
  | lam a p ih =>
    rw [subst,compile,compile,Mixed.bind_lam,bind_closed (a.sorted [])]
    rw [ih _ _ (upEq s r h a)]

theorem compile_inst (t : Form (a::Γ) b) (x : Form Γ a) :
    (t.inst x).compile = t.compile.inst x.compile := by
  apply compile_subst
  intro k i; cases i <;> rfl

end Form
end ProofSTT.Foundation.Hierarchy.Higher
