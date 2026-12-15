import ProofSTT.Foundation.Hierarchy.Tarski.Naturality

/-!
A finite dependent language, with explicit Tarski codes and universe
changes. Both types and *names* of values elaborate to set expressions.
The typing judgment separately checks that a name denotes a singleton.
No source constructor accepts a predicate, set, or higher-level literal.
-/
namespace ProofSTT.Foundation.Hierarchy.Tarski

inductive E where
  | var (n : Nat)
  | bot
  | lit (v : Val)
  | univ (i : Nat)
  | code (a : E)
  | el (i : Nat) (c : E)
  | neg (a : E)
  | join (a b : E)
  | meet (a b : E)
  | prod (a b : E)
  | arr (a b : E)
  | union (i : Nat) (a b : E)
  | all (i : Nat) (b : E)
  | power (i : Nat) (a : E)
  | promote (i n : Nat) (a : E)
  | raise (i n : Nat) (x : E)
  | lower (i n : Nat) (x : E)
  | pi (i j : Nat) (a b : E)
  | sigma (i j : Nat) (a b : E)
  | lam (i j : Nat) (a t : E)
  | app (i j : Nat) (f x : E)
  | pair (i j : Nat) (x y : E)
  | fst (i j : Nat) (p : E)
  | snd (i j : Nat) (p : E)
  | eq (i : Nat) (x y : E)
  | incl (i : Nat) (a b : E)
  deriving Repr, DecidableEq, Inhabited

namespace E
open Promotion

def unit := lit .nil

def compile : E → Term
  | .var n => .var n
  | .bot => .bot
  | .lit v => .lit v
  | .univ i => Term.universeOf i
  | .code a => .box a.compile
  | .el i c => Term.decodeSet i c.compile
  | .neg a => .neg a.compile
  | .join a b => .join a.compile b.compile
  | .meet a b => .meet a.compile b.compile
  | .prod a b => .prod a.compile b.compile
  | .arr a b => .arr a.compile b.compile
  | .union i a b => .iUnion i a.compile b.compile
  | .all i b => .all i b.compile
  | .power i a => Term.power i a.compile
  | .promote i n a => (iterate i n).send a.compile
  | .raise i n x => (iterate i n).raise x.compile
  | .lower i n x => (iterate i n).back x.compile
  | .pi i j a b => Mixed.pi (left i j) (right i j) a.compile b.compile
  | .sigma i j a b => Mixed.sum (left i j) (right i j) a.compile b.compile
  | .lam i j a t => Mixed.lam (left i j) (right i j) a.compile t.compile
  | .app i j f x => Mixed.app (left i j) (right i j) f.compile x.compile
  | .pair i j x y => Mixed.pack (left i j) (right i j) x.compile y.compile
  | .fst i j p => Mixed.first (left i j) p.compile
  | .snd i j p => Mixed.second (right i j) p.compile
  | .eq i x y => Term.eqv i x.compile y.compile
  | .incl i a b => Term.inc i a.compile b.compile

/-- The source includes the entire ranked algebra. -/
def core : Term → E
  | .bot => .bot
  | .lit v => .lit v
  | .var n => .var n
  | .join a b => .join (core a) (core b)
  | .meet a b => .meet (core a) (core b)
  | .neg a => .neg (core a)
  | .prod a b => .prod (core a) (core b)
  | .arr a b => .arr (core a) (core b)
  | .iUnion i a b => .union i (core a) (core b)
  | .all i b => .all i (core b)
  | .box a => .code (core a)

@[simp] theorem compile_core (t : Term) : (core t).compile = t := by
  induction t <;> simp only [core,compile, *]

/-- Variables in the three dependent binding forms and in both algebra binders
are de Bruijn indices. In each case only the body opens a new slot. -/
def walk {α : Type} (get : α → Nat → E) (lift : α → α) (s : α) : E → E
  | .var n => get s n
  | .bot => .bot
  | .lit v => .lit v
  | .univ i => .univ i
  | .code a => .code (walk get lift s a)
  | .el i c => .el i (walk get lift s c)
  | .neg a => .neg (walk get lift s a)
  | .join a b => .join (walk get lift s a) (walk get lift s b)
  | .meet a b => .meet (walk get lift s a) (walk get lift s b)
  | .prod a b => .prod (walk get lift s a) (walk get lift s b)
  | .arr a b => .arr (walk get lift s a) (walk get lift s b)
  | .union i a b => .union i (walk get lift s a) (walk get lift (lift s) b)
  | .all i b => .all i (walk get lift (lift s) b)
  | .power i a => .power i (walk get lift s a)
  | .promote i n a => .promote i n (walk get lift s a)
  | .raise i n x => .raise i n (walk get lift s x)
  | .lower i n x => .lower i n (walk get lift s x)
  | .pi i j a b => .pi i j (walk get lift s a) (walk get lift (lift s) b)
  | .sigma i j a b => .sigma i j (walk get lift s a) (walk get lift (lift s) b)
  | .lam i j a t => .lam i j (walk get lift s a) (walk get lift (lift s) t)
  | .app i j f x => .app i j (walk get lift s f) (walk get lift s x)
  | .pair i j x y => .pair i j (walk get lift s x) (walk get lift s y)
  | .fst i j p => .fst i j (walk get lift s p)
  | .snd i j p => .snd i j (walk get lift s p)
  | .eq i x y => .eq i (walk get lift s x) (walk get lift s y)
  | .incl i a b => .incl i (walk get lift s a) (walk get lift s b)

def rename := walk (α := Nat → Nat) (fun r n => .var (r n)) T.liftRen

def up := rename Nat.succ

def liftSub (s : Nat → E) := push (.var 0) (fun n => (s n).up)

def bind := walk (α := Nat → E) id liftSub

def inst (b x : E) := b.bind (push x E.var)

open Term in
theorem compile_walk {α : Type} {get : α → Nat → E} {lift : α → α} (σ : α → Nat → Term)
    (point : ∀ s n, (get s n).compile = σ s n) (under : ∀ s, σ (lift s) = Term.liftSub (σ s))
    (s : α) (a : E) : (walk get lift s a).compile = a.compile.bind (σ s) := by
  have u (i s) := bind_closed (valid_universe [] i) (σ s)
  induction a generalizing s <;>
    simp only [walk,compile,Term.bind,bind_decode,Derivation.bind_power,bind_eqv,bind_inc,
      Promotion.bind_send,Promotion.bind_raise,Promotion.bind_back,Mixed.bind_pi,Mixed.bind_sum,
      Mixed.bind_lam,Mixed.bind_app,Mixed.bind_pack,Mixed.bind_first,Mixed.bind_second, *]

theorem compile_rename (r : Nat → Nat) (a : E) :
    (a.rename r).compile = a.compile.rename r := by
  have e : ∀ r, Term.var ∘ T.liftRen r = Term.liftSub (Term.var ∘ r) := by
    intro r; funext n; cases n <;> rfl
  rw [rename,compile_walk (fun t => Term.var ∘ t) (fun _ _ => rfl) e,
    ← Term.bind_rename,Term.bind_id]

theorem compile_up (a : E) : a.up.compile = a.compile.up := compile_rename ..

theorem compile_bind (s : Nat → E) (a : E) :
    (a.bind s).compile = a.compile.bind (fun n => (s n).compile) := by
  refine compile_walk (get := id) (lift := liftSub) (fun (t : Nat → E) n => (t n).compile)
    (fun _ _ => rfl) ?_ s a
  intro t; funext n
  cases n with
  | zero => rfl
  | succ n => exact compile_up (t n)

theorem compile_inst (a x : E) : (a.inst x).compile = a.compile.inst x.compile := by
  have e : (fun n => (push x E.var n).compile) = push x.compile Term.var := by
    funext n; cases n <;> rfl
  rw [inst,compile_bind,e]; rfl

end E
end ProofSTT.Foundation.Hierarchy.Tarski
