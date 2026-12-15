import ProofSTT.Foundation.Hierarchy.Higher.Base

/-!
Standard finite-type arithmetic as a *source* language. There are no
function constants supplied by the host. A higher-order variable can
range over the full space of maps. The compiler emits only Term syntax.
-/
namespace ProofSTT.Foundation.Hierarchy.Higher
open Term Ty

inductive Kind where
  | num
  | prop
  | fn (input output : Kind)
  deriving DecidableEq, Repr

namespace Kind

@[reducible] def meaning : Kind → Type
  | .num => Nat
  | .prop => Prop
  | .fn a b => a.meaning → b.meaning

def level : Kind → Nat
  | .num | .prop => 0
  | .fn a b => max a.level b.level + 1

def carrier : Kind → Term
  | .num => numbers
  | .prop => bits
  | .fn a b => Mixed.pi (Promotion.left a.level b.level) (Promotion.right a.level b.level)
      a.carrier b.carrier.up

noncomputable def coding : (a : Kind) → Coding a.meaning a.level a.carrier
  | .num => nats
  | .prop => props
  | .fn a b => Coding.arrow (coding a) (coding b)
      (Promotion.left a.level b.level) (Promotion.right a.level b.level)

theorem sorted (a : Kind) (Γ : Scope) : a.carrier.valid Γ a.level :=
  valid_append a.coding.valid Γ

end Kind

inductive Index : List Kind → Kind → Type where
  | here {Γ a} : Index (a::Γ) a
  | next {Γ a b} (x : Index Γ a) : Index (b::Γ) a

abbrev Values (Γ : List Kind) := ∀ {a : Kind}, Index Γ a → a.meaning

def emptyEnv : Values [] := fun x => nomatch x

def extendEnv {Γ a} (ν : Values Γ) (y : Kind.meaning a) : Values (a::Γ)
  | _, .here => y
  | _, .next x => ν x

def Index.pos {Γ a} : Index Γ a → Nat
  | .here => 0
  | .next x => x.pos + 1

def scope (Γ : List Kind) : Scope := Γ.map Kind.level


theorem Index.valid {Γ a} (x : Index Γ a) : (Term.var x.pos).valid (scope Γ) a.level := by
  induction x with
  | here => exact valid_here _ _
  | next _ ih => exact ih

inductive Form : List Kind → Kind → Type where
  | var {Γ a} (x : Index Γ a) : Form Γ a
  | num {Γ} (n : Nat) : Form Γ .num
  | succ {Γ} (t : Form Γ .num) : Form Γ .num
  | plus {Γ} (x y : Form Γ .num) : Form Γ .num
  | times {Γ} (x y : Form Γ .num) : Form Γ .num
  | absurd {Γ} : Form Γ .prop
  | implies {Γ} (p q : Form Γ .prop) : Form Γ .prop
  | equal {Γ a} (s t : Form Γ a) : Form Γ .prop
  | every {Γ} (a : Kind) (p : Form (a::Γ) .prop) : Form Γ .prop
  | lam {Γ} (a : Kind) {b} (t : Form (a::Γ) b) : Form Γ (.fn a b)
  | app {Γ a b} (f : Form Γ (.fn a b)) (x : Form Γ a) : Form Γ b

namespace Form

def value {Γ a} (ν : Values Γ) : Form Γ a → a.meaning
  | .var x => ν x
  | .num n => n
  | .succ x => (value ν x : Nat).succ
  | .plus x y => Nat.add (value ν x) (value ν y)
  | .times x y => Nat.mul (value ν x) (value ν y)
  | .absurd => False
  | .implies p q => value ν p → value ν q
  | .equal s t => value ν s = value ν t
  | .every a p => ∀ x : a.meaning, value (extendEnv ν x) p
  | .lam a t => fun x : a.meaning => value (extendEnv ν x) t
  | .app f x => value ν f (value ν x)

def compile {Γ a} : Form Γ a → Term
  | .var x => .var x.pos
  | .num n => .lit (Algebra.T.encode n)
  | .succ x => .prod truth x.compile
  | .plus x y => applyPrim .add x.compile y.compile
  | .times x y => applyPrim .mul x.compile y.compile
  | .absurd => .lit (.atom "false")
  | .implies p q => decideP (imp (read p.compile) (read q.compile))
  | .equal (a := b) s t => decideP (eqv b.level s.compile t.compile)
  | .every b p => decideP (Term.every b.level b.carrier (read p.compile))
  | .lam b (b := c) t => Mixed.lam (Promotion.left b.level c.level)
      (Promotion.right b.level c.level) b.carrier t.compile
  | .app (a := b) (b := c) f x => Mixed.app (Promotion.left b.level c.level)
      (Promotion.right b.level c.level) f.compile x.compile

theorem sorted {Γ a} (t : Form Γ a) : t.compile.valid (scope Γ) a.level := by
  induction t with
  | var x => exact x.valid
  | num | absurd => rfl
  | succ _ h => exact Bool.and_eq_true_iff.mpr ⟨rfl,h⟩
  | plus _ _ l r => exact valid_prim Algebra.Arithmetic.add_closed l r
  | times _ _ l r => exact valid_prim Algebra.Arithmetic.mul_closed l r
  | implies _ _ l r =>
    exact valid_decide (Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,valid_read l⟩,valid_read r⟩)
  | equal _ _ l r => exact valid_decide (valid_eqv l r)
  | every a _ h => exact valid_decide (valid_every (a.sorted _) (valid_read h))
  | lam a _ h => exact Mixed.valid_lam _ _ (a.sorted _) h
  | app _ _ l r => exact Mixed.valid_app _ _ l r

end Form
end ProofSTT.Foundation.Hierarchy.Higher
