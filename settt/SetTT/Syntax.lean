/-!
# Syntax

Values, terms, runtime type tests, and types of the calculus.

Terms use de Bruijn indices. A closure `Val.clo b` holds a body `b` in which variable `0` is
the closure itself (for recursion) and variable `1` is its argument. Terms embed closures with
`Tm.clo`, which substitution never enters: closures are closed by construction of evaluation,
and we never need to prove it.
-/

namespace SetTT

/-- Runtime type tests: the types that a `case` can test a value against. Membership is
decidable, as it is for Elixir guards. -/
inductive Test where
  | any
  | atom (a : String)
  | atoms
  | int
  | prod (s t : Test)
  | fn
  | or (s t : Test)
  | and (s t : Test)
  | not (t : Test)
  deriving DecidableEq, Repr

/-- Primitive operations: integer arithmetic and comparisons, and equality of data. Comparisons
return the atoms `true` and `false`. -/
inductive Prim where
  | add
  | sub
  | mul
  | lt
  | le
  /-- Equality of data: atoms, integers, and pairs of data. It is undefined on functions and
  codes, which are compared by their behaviour, not their syntax. -/
  | eqv
  deriving DecidableEq, Repr

/-- Type formers, for codes: types as values. -/
inductive Former where
  | univ (j : Nat)
  | any
  | empty
  | atom (a : String)
  | atoms
  | int
  | prod
  /-- `code arr A F` is `Π x : A. F x`: the codomain is a function from `A` to codes. -/
  | arr
  | or
  | and
  | not
  | all
  | ex
  | eq
  | lt
  | sing
  | tvar (n : Nat)
  | mu
  /-- The least fixpoint of a positive code, for inductive predicates. -/
  | lfp
  /-- The universe whose level is the value of the first argument, an integer. -/
  | univV
  deriving DecidableEq, Repr

/-- Terms. `case e t e₁ e₂` evaluates `e` and continues with `e₁` when its value passes the
test `t`, and with `e₂` otherwise. It binds nothing: occurrence typing refines the type of the
scrutinee variable in place. `clo b` is a closure value inside a term: substitution does not
enter it, as its body is closed but for the closure itself and its argument. -/
inductive Tm where
  | var (i : Nat)
  | atom (a : String)
  | int (n : Int)
  | pair (a b : Tm)
  | fst (a : Tm)
  | snd (a : Tm)
  | fix (b : Tm)
  | clo (b : Tm)
  | app (f a : Tm)
  | case (e : Tm) (t : Test) (e₁ e₂ : Tm)
  /-- `code f a b` builds the code of a type, from the values of `a` and `b`. -/
  | code (f : Former) (a b : Tm)
  /-- A primitive operation on the values of `a` and `b`. -/
  | prim (p : Prim) (a b : Tm)
  deriving DecidableEq, Repr

/-- Values: atoms, integers, pairs (Elixir tuples are nested pairs), and recursive closures,
whose body has variable `0` for the closure itself and variable `1` for its argument. -/
inductive Val where
  | atom (a : String)
  | int (n : Int)
  | pair (v w : Val)
  | clo (b : Tm)
  /-- The code of a type: types are values. -/
  | code (f : Former) (A B : Val)
  deriving DecidableEq, Repr

/-- Values as terms. -/
def Val.tm : Val → Tm
  | .atom a => .atom a
  | .int n => .int n
  | .pair v w => .pair v.tm w.tm
  | .clo b => .clo b
  | .code f A B => .code f A.tm B.tm

/-- The size of a value: the measure by which recursion on data terminates. -/
def Val.size : Val → Nat
  | .pair v w => v.size + w.size + 1
  | _ => 1

theorem Val.size_pos (v : Val) : 0 < v.size := by
  cases v <;> simp [Val.size]

/-- Types. Term variables are de Bruijn indices shared with terms; `arr`, `all` and `ex` bind a
term variable in their second argument. `tvar`/`mu` are recursive type variables and binders,
with their own indices. -/
inductive Ty where
  | any
  | empty
  | atom (a : String)
  | atoms
  | int
  | prod (A B : Ty)
  /-- `arr A B` is the dependent function type `Π x : A. B`. -/
  | arr (A B : Ty)
  | or (A B : Ty)
  | and (A B : Ty)
  | not (A : Ty)
  | tvar (n : Nat)
  /-- `mu A` is the recursive type `μ X. A`, with `X` guarded by products in `A`. -/
  | mu (A : Ty)
  /-- `all A B` is the intersection `⋂ x : A. B`: the values in `B` for every `x` in `A`. -/
  | all (A B : Ty)
  /-- `ex A B` is the union `⋃ x : A. B`: the values in `B` for some `x` in `A`. -/
  | ex (A B : Ty)
  /-- `eq a b` is the proposition that `a` and `b` evaluate to the same value. -/
  | eq (a b : Tm)
  /-- `lt a b` is the proposition that the value of `a` is smaller than the value of `b`. -/
  | lt (a b : Tm)
  /-- `sing a` is the singleton type of the value of `a`. -/
  | sing (a : Tm)
  /-- The universe of the codes of types at level `j`. -/
  | univ (j : Nat)
  /-- `el a` is the type whose code is the value of `a`. -/
  | el (a : Tm)
  /-- `lfp A` is the least fixpoint of `X ↦ A`, for `X` positive in `A`: inductive predicates. -/
  | lfp (A : Ty)
  /-- `allT A` is `⋂ X. A`, over all sets of values: impredicative second-order quantification. -/
  | allT (A : Ty)
  /-- `exT A` is `⋃ X. A`. -/
  | exT (A : Ty)
  /-- `univL a` is the universe whose level is the value of `a`: universe polymorphism. -/
  | univL (a : Tm)
  /-- `holds a` is the proposition that the type with code `a` is inhabited. -/
  | holds (a : Tm)
  /-- `ext a b` is the proposition that `a` and `b` evaluate to values that behave alike: equal
  data, and functions that agree on every argument (applicative bisimilarity). -/
  | ext (a b : Tm)
  deriving DecidableEq, Repr

/-! ## Renaming and substitution of term variables -/

/-- Lift a renaming under a binder. -/
def upr (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

def Tm.rename (r : Nat → Nat) : Tm → Tm
  | .var i => .var (r i)
  | .atom a => .atom a
  | .int n => .int n
  | .clo b => .clo b
  | .pair a b => .pair (a.rename r) (b.rename r)
  | .fst a => .fst (a.rename r)
  | .snd a => .snd (a.rename r)
  | .fix b => .fix (b.rename (upr (upr r)))
  | .app f a => .app (f.rename r) (a.rename r)
  | .case e t e₁ e₂ => .case (e.rename r) t (e₁.rename r) (e₂.rename r)
  | .code f a b => .code f (a.rename r) (b.rename r)
  | .prim p a b => .prim p (a.rename r) (b.rename r)

def Tm.shift (t : Tm) : Tm := t.rename Nat.succ

/-- Extend a substitution with a term for variable `0`. -/
def scons {α : Type} (a : α) (σ : Nat → α) : Nat → α
  | 0 => a
  | i + 1 => σ i

@[inherit_doc] infixr:67 " ⊳ " => scons

/-- Lift a substitution under a binder. -/
def ups (σ : Nat → Tm) : Nat → Tm := .var 0 ⊳ fun i => (σ i).shift

def Tm.subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .atom a => .atom a
  | .int n => .int n
  | .clo b => .clo b
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .fst a => .fst (a.subst σ)
  | .snd a => .snd (a.subst σ)
  | .fix b => .fix (b.subst (ups (ups σ)))
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .case e t e₁ e₂ => .case (e.subst σ) t (e₁.subst σ) (e₂.subst σ)
  | .code f a b => .code f (a.subst σ) (b.subst σ)
  | .prim p a b => .prim p (a.subst σ) (b.subst σ)

/-- Environments of values for the free term variables. -/
abbrev Env := Nat → Val

/-- Close a term with an environment. -/
def Tm.close (ρ : Env) (t : Tm) : Tm := t.subst fun i => (ρ i).tm

/-- The body of a closure applied to itself and to an argument. -/
def Tm.inst2 (b : Tm) (c v : Val) : Tm := b.subst (c.tm ⊳ v.tm ⊳ .var)

def Ty.rename (r : Nat → Nat) : Ty → Ty
  | .prod A B => .prod (A.rename r) (B.rename r)
  | .arr A B => .arr (A.rename r) (B.rename (upr r))
  | .or A B => .or (A.rename r) (B.rename r)
  | .and A B => .and (A.rename r) (B.rename r)
  | .not A => .not (A.rename r)
  | .mu A => .mu (A.rename r)
  | .all A B => .all (A.rename r) (B.rename (upr r))
  | .ex A B => .ex (A.rename r) (B.rename (upr r))
  | .eq a b => .eq (a.rename r) (b.rename r)
  | .lt a b => .lt (a.rename r) (b.rename r)
  | .sing a => .sing (a.rename r)
  | .el a => .el (a.rename r)
  | .lfp A => .lfp (A.rename r)
  | .allT A => .allT (A.rename r)
  | .exT A => .exT (A.rename r)
  | .univL a => .univL (a.rename r)
  | .holds a => .holds (a.rename r)
  | .ext a b => .ext (a.rename r) (b.rename r)
  | A => A

def Ty.shift (A : Ty) : Ty := A.rename Nat.succ

def Ty.subst (σ : Nat → Tm) : Ty → Ty
  | .prod A B => .prod (A.subst σ) (B.subst σ)
  | .arr A B => .arr (A.subst σ) (B.subst (ups σ))
  | .or A B => .or (A.subst σ) (B.subst σ)
  | .and A B => .and (A.subst σ) (B.subst σ)
  | .not A => .not (A.subst σ)
  | .mu A => .mu (A.subst σ)
  | .all A B => .all (A.subst σ) (B.subst (ups σ))
  | .ex A B => .ex (A.subst σ) (B.subst (ups σ))
  | .eq a b => .eq (a.subst σ) (b.subst σ)
  | .lt a b => .lt (a.subst σ) (b.subst σ)
  | .sing a => .sing (a.subst σ)
  | .el a => .el (a.subst σ)
  | .lfp A => .lfp (A.subst σ)
  | .allT A => .allT (A.subst σ)
  | .exT A => .exT (A.subst σ)
  | .univL a => .univL (a.subst σ)
  | .holds a => .holds (a.subst σ)
  | .ext a b => .ext (a.subst σ) (b.subst σ)
  | A => A

/-- Instantiate the binder of a type with a term. -/
def Ty.inst (B : Ty) (a : Tm) : Ty := B.subst (a ⊳ .var)

end SetTT
