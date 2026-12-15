import ProofSTT.Algebra.Kernel
import Std.Data.HashMap

/-!
Optional sharing for large certificates. A bundle stores type nodes in
topological order. At a node's root a variable is an ordinary type variable.
A child position or a type field of the root certificate must instead hold
a variable giving a table index. No references enter the kernel.
-/
namespace ProofSTT.Algebra

structure Bundle where
  nodes : Array T
  root : Certificate

namespace Bundle

variable {M : Type → Type} [Monad M]

private def annotation (f : T → M T) : Annotation → M Annotation
  | .cons a b => return .cons (← annotation f a) (← annotation f b)
  | .app a b => return .app (← annotation f a) (← annotation f b)
  | .lam a b => return .lam (← f a) (← annotation f b)
  | .ifNil t y n => return .ifNil (← annotation f t) (← annotation f y) (← annotation f n)
  | .select t c e j => return .select (← annotation f t) c (← annotation f e) j
  | .recList a b z s => return .recList (← f a) (← f b) (← annotation f z) (← annotation f s)
  | .cast e t => return .cast (← annotation f e) (← f t)
  | a => pure a

private def fact (f : T → M T) : Dependent.Fact → M Dependent.Fact
  | .capture ts b => return .capture (← ts.mapM f) b
  | .evaluate ts b x => return .evaluate (← ts.mapM f) b (← f x)
  | .invoke g x a => return .invoke (← f g) (← f x) (← f a)
  | .unpack p a b => return .unpack (← f p) (← f a) (← f b)

private def rule (f : T → M T) : Rule → M Rule
  | .schema a b args => return .schema (← f a) (← f b) (← args.mapM f)
  | .cut a b => return .cut (← f a) (← f b)
  | .trans c => return .trans (← f c)
  | .component c b => return .component (← f c) b
  | .allL a => return .allL (← f a)
  | .exR a => return .exR (← f a)
  | .reflect a b => return .reflect (← f a) (← f b)
  | .fold b => return .fold (← f b)
  | .unroll b => return .unroll (← f b)
  | .fact s => return .fact (← fact f s)
  | .program a b => return .program (← f a) (← annotation f b)
  | .literal t => return .literal (← f t)
  | .paired a b => return .paired (← f a) (← f b)
  | .mono t x y => return .mono (← f t) (← f x) (← f y)
  | .replace t x y => return .replace (← f t) (← f x) (← f y)
  | r => pure r

private def visit (f : T → M T) (c : Certificate) : M Certificate := do
  return ⟨← f c.lhs,← f c.rhs,← c.proof.mapM (rule f)⟩

private def lookup (ts : Array T) : T → Option T
  | .var i => ts[i]?
  | _ => none

private def expandNode (ts : Array T) : T → Option T
  | .join a b => return .join (← lookup ts a) (← lookup ts b)
  | .meet a b => return .meet (← lookup ts a) (← lookup ts b)
  | .prod a b => return .prod (← lookup ts a) (← lookup ts b)
  | .arr a b => return .arr (← lookup ts a) (← lookup ts b)
  | .neg a => return .neg (← lookup ts a)
  | .all a => return .all (← lookup ts a)
  | t => some t

def expand (b : Bundle) : Option Certificate := do
  let ts ← b.nodes.foldlM (fun ts t => do return ts.push (← expandNode ts t)) (#[] : Array T)
  visit (lookup ts) b.root

def check (b : Bundle) := b.expand.any Certificate.check

theorem sound {b : Bundle} (h : b.check) :
    ∃ c, b.expand = some c ∧ ∀ ρ, Ty.sub (c.lhs.den ρ) (c.rhs.den ρ) := by
  unfold check at h
  cases e : b.expand with
  | none => simp [e] at h
  | some c =>
    simp [e] at h
    exact ⟨c,rfl,Certificate.sound h⟩

deriving instance Hashable for Expr, T

private structure Table where
  nodes : Array T := #[]
  ids : Std.HashMap T Nat := {}

private def intern (t : T) : StateM Table T := do
  if let some i := (← get).ids[t]? then return .var i
  let node ← match t with
    | .join a b => pure (T.join (← intern a) (← intern b))
    | .meet a b => pure (T.meet (← intern a) (← intern b))
    | .prod a b => pure (T.prod (← intern a) (← intern b))
    | .arr a b => pure (T.arr (← intern a) (← intern b))
    | .neg a => pure (T.neg (← intern a))
    | .all a => pure (T.all (← intern a))
    | _ => pure t
  let i := (← get).nodes.size
  modify fun s => ⟨s.nodes.push node,s.ids.insert t i⟩
  return .var i

def pack (c : Certificate) : Bundle :=
  let (r,t) := (visit intern c).run {}
  ⟨t.nodes,r⟩

end Bundle
end ProofSTT.Algebra
