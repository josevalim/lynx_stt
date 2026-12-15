/-!
# Syntax of the core

Programs are an untyped call-by-value language over Elixir-like values. Types are Castagna's
algebra (basic types, products, arrows, union, complement, recursive types) extended with three
formers:

* `sing x`, the singleton of the value of variable `x`;
* `big A B`, the dependent union `⋃ x : A. B`, the only binder;
* `univ n` and `el x`: the sets of level `n`, and the members of the set `x`.

Types contain variables and closed programs (`val t`, named constants), never open terms. Value variables (bound by `big` and by contexts)
and type variables (bound by `mu`) are separate de Bruijn namespaces.
-/

namespace STT

/-- Runtime type tests, as in Elixir guards. -/
inductive Test where
  | any
  | atom (a : String)
  | atoms
  | int
  | prod (s t : Test)
  | fn
  | or (s t : Test)
  | not (t : Test)
  deriving DecidableEq, Repr

/-- Primitive operations. Comparisons return the atoms `true` and `false`. `eqv` is equality
of data, undefined on functions and sets. -/
inductive Prim where
  | add
  | sub
  | mul
  | lt
  | le
  | eqv
  deriving DecidableEq, Repr

/-- Programs. `fix b` is the recursive function `f x -> b`: in `b`, variable `0` is the
argument, `1` is the function itself, and `i + 2` is variable `i` of the enclosing scope. -/
inductive Tm where
  | var (i : Nat)
  | atom (a : String)
  | int (n : Int)
  | pair (a b : Tm)
  | fst (a : Tm)
  | snd (a : Tm)
  | fix (b : Tm)
  | app (f a : Tm)
  | case (e : Tm) (t : Test) (e₁ e₂ : Tm)
  | prim (p : Prim) (a b : Tm)
  deriving DecidableEq, Repr

/-- Types. -/
inductive Ty where
  | atom (a : String)
  | atoms
  | num (n : Int)
  | ints
  | prod (A B : Ty)
  /-- Total functions: `f : A → B` when `f` is a closure that returns a value of `B` on every
  argument in `A`. -/
  | arr (A B : Ty)
  | or (A B : Ty)
  | not (A : Ty)
  | empty
  | tvar (X : Nat)
  /-- The least fixpoint of a type whose variable `0` occurs positively. -/
  | mu (A : Ty)
  /-- The singleton of the value of variable `x`. -/
  | sing (x : Nat)
  /-- `big A B` is `⋃ x : A. B`; `B` binds the value variable `0`. -/
  | big (A B : Ty)
  /-- The sets whose members are all of rank at most `n`. -/
  | univ (n : Nat)
  /-- The members of the set `x`. -/
  | el (x : Nat)
  /-- The singleton of the value of a closed program: a named constant, such as a function
  whose properties a proof states. Substitution never enters it. -/
  | val (t : Tm)
  deriving DecidableEq, Repr

namespace Ty

def any : Ty := .not .empty
def and (A B : Ty) : Ty := .not (.or (.not A) (.not B))
def diff (A B : Ty) : Ty := .and A (.not B)

/-- Lift a renaming under a binder. -/
def up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r n + 1

/-- Rename value variables. -/
def rename (r : Nat → Nat) : Ty → Ty
  | .prod A B => .prod (A.rename r) (B.rename r)
  | .arr A B => .arr (A.rename r) (B.rename r)
  | .or A B => .or (A.rename r) (B.rename r)
  | .not A => .not (A.rename r)
  | .mu A => .mu (A.rename r)
  | .sing x => .sing (r x)
  | .big A B => .big (A.rename r) (B.rename (up r))
  | .el x => .el (r x)
  | A => A

/-- Shift value variables, to move a type under one more binder. -/
def shift (A : Ty) : Ty := A.rename Nat.succ

/-- The renaming that instantiates the bound variable `0` with the variable `x`. -/
def instVar (x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => n

/-- Instantiate the bound variable `0` with the variable `x`. -/
def inst (B : Ty) (x : Nat) : Ty := B.rename (instVar x)

/-- Rename type variables. -/
def trename (r : Nat → Nat) : Ty → Ty
  | .prod A B => .prod (A.trename r) (B.trename r)
  | .arr A B => .arr (A.trename r) (B.trename r)
  | .or A B => .or (A.trename r) (B.trename r)
  | .not A => .not (A.trename r)
  | .tvar X => .tvar (r X)
  | .mu A => .mu (A.trename (up r))
  | .big A B => .big (A.trename r) (B.trename r)
  | A => A

/-- Lift a type substitution under a `mu`. -/
def tup (σ : Nat → Ty) : Nat → Ty
  | 0 => .tvar 0
  | X + 1 => (σ X).trename Nat.succ

/-- Substitute type variables. Under a `big` binder, the substituted types are shifted. -/
def tsub (σ : Nat → Ty) : Ty → Ty
  | .prod A B => .prod (A.tsub σ) (B.tsub σ)
  | .arr A B => .arr (A.tsub σ) (B.tsub σ)
  | .or A B => .or (A.tsub σ) (B.tsub σ)
  | .not A => .not (A.tsub σ)
  | .tvar X => σ X
  | .mu A => .mu (A.tsub (tup σ))
  | .big A B => .big (A.tsub σ) (B.tsub fun X => (σ X).shift)
  | A => A

/-- Unfold `μ A` one step: substitute `P` for the type variable `0` of `A`. -/
def open1 (A P : Ty) : Ty := A.tsub fun | 0 => P | X + 1 => .tvar X

/-- `A.pol p X`: the type variable `X` occurs in `A` only positively (`p = true`) or only
negatively (`p = false`). -/
def pol : Bool → Nat → Ty → Bool
  | p, X, .tvar Y => p || Y != X
  | p, X, .prod A B | p, X, .or A B | p, X, .big A B => A.pol p X && B.pol p X
  | p, X, .arr A B => A.pol (!p) X && B.pol p X
  | p, X, .not A => A.pol (!p) X
  | p, X, .mu A => A.pol p (X + 1)
  | _, _, _ => true

/-- A well-formed `μ`: every `mu` in the type binds a variable that occurs positively. -/
def wf : Ty → Bool
  | .prod A B | .arr A B | .or A B | .big A B => A.wf && B.wf
  | .not A => A.wf
  | .mu A => A.pol true 0 && A.wf
  | _ => true

end Ty

/-- Rename the variables of a program. -/
def Tm.rename (r : Nat → Nat) : Tm → Tm
  | .var i => .var (r i)
  | .pair a b => .pair (a.rename r) (b.rename r)
  | .fst a => .fst (a.rename r)
  | .snd a => .snd (a.rename r)
  | .fix b => .fix (b.rename (Ty.up (Ty.up r)))
  | .app f a => .app (f.rename r) (a.rename r)
  | .case e t e₁ e₂ => .case (e.rename r) t (e₁.rename r) (e₂.rename r)
  | .prim p a b => .prim p (a.rename r) (b.rename r)
  | t => t

end STT
