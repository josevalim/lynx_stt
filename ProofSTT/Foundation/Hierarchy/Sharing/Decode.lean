import ProofSTT.Foundation.Hierarchy.Kernel

/-!
Topologically ordered sharing of ranked terms in large certificates.
Children of nodes and ranked term arguments in the root certificate
must be references to earlier nodes. A variable at the root of a node
is a genuine variable. Nested base proofs have their own grammar.
-/
namespace ProofSTT.Foundation.Hierarchy

structure Packed where
  nodes : Array Term
  root : Certificate

namespace Packed

abbrev Decode (α : Type) := Array Term → α → Option α

def ref : Decode Term
  | ts, .var i => ts[i]?
  | _, _ => none

def node (ts : Array Term) : Term → Option Term
  | .join a b => return .join (← ref ts a) (← ref ts b)
  | .meet a b => return .meet (← ref ts a) (← ref ts b)
  | .neg a => return .neg (← ref ts a)
  | .prod a b => return .prod (← ref ts a) (← ref ts b)
  | .arr a b => return .arr (← ref ts a) (← ref ts b)
  | .iUnion j a b => return .iUnion j (← ref ts a) (← ref ts b)
  | .all j b => return .all j (← ref ts b)
  | .box a => return .box (← ref ts a)
  | t => some t

def readNodes (nodes : Array Term) : Option (Array Term) :=
  nodes.foldlM (fun ts t => do return ts.push (← node ts t)) #[]

def readList {α} (d : Decode α) : Decode (List α) := fun ts xs => xs.mapM (d ts)

def order (ts : Array Term) : Order → Option Order
  | .trans c => return .trans (← ref ts c)
  | .cut i x y => return .cut i (← ref ts x) (← ref ts y)
  | .split i x y => return .split i (← ref ts x) (← ref ts y)
  | .byCases x => return .byCases (← ref ts x)
  | .empty i x => return .empty i (← ref ts x)
  | .replace i t x y => return .replace i (← ref ts t) (← ref ts x) (← ref ts y)
  | r => some r

def binder (ts : Array Term) : Binder → Option Binder
  | .unionR x => return .unionR (← ref ts x)
  | .interL x => return .interL (← ref ts x)
  | .allL x => return .allL (← ref ts x)
  | .exR x => return .exR (← ref ts x)
  | r => some r

def bridge (ts : Array Term) : Bridge → Option Bridge
  | .boxed i x => return .boxed i (← ref ts x)
  | .paired i x y => return .paired i (← ref ts x) (← ref ts y)
  | .graph f x y => return .graph (← ref ts f) (← ref ts x) (← ref ts y)
  | r => some r

def function (ts : Array Term) : MapRule → Option MapRule
  | .intro d p t => return .intro (← ref ts d) (← ref ts p) (← ref ts t)
  | .apply d p f x => return .apply (← ref ts d) (← ref ts p) (← ref ts f) (← ref ts x)
  | .beta d t x => return .beta (← ref ts d) (← ref ts t) (← ref ts x)
  | .eta d p f => return .eta (← ref ts d) (← ref ts p) (← ref ts f)

def pair (ts : Array Term) : PairRule → Option PairRule
  | .intro d p x y => return .intro (← ref ts d) (← ref ts p) (← ref ts x) (← ref ts y)
  | .elim d p t => return .elim (← ref ts d) (← ref ts p) (← ref ts t)
  | .beta x y => return .beta (← ref ts x) (← ref ts y)
  | .eta d p t => return .eta (← ref ts d) (← ref ts p) (← ref ts t)

def calculation (ts : Array Term) : Calculation → Option Calculation
  | .singleton p x => return .singleton p (← ref ts x)
  | .reduce a b via xs => return .reduce a b via (← readList ref ts xs)

def rule (ts : Array Term) : Rule → Option Rule
  | .order r => return .order (← order ts r)
  | .bind r => return .bind (← binder ts r)
  | .bridge r => return .bridge (← bridge ts r)
  | .map i j r => return .map i j (← function ts r)
  | .pair i j r => return .pair i j (← pair ts r)
  | .calculate r => return .calculate (← calculation ts r)

def readRoot (ts : Array Term) (c : Certificate) : Option Certificate := do
  return ⟨c.level,← ref ts c.lhs,← ref ts c.rhs,← readList rule ts c.proof⟩

def expand (b : Packed) : Option Certificate := do readRoot (← readNodes b.nodes) b.root

def check (b : Packed) := b.expand.any Certificate.check

theorem sound {b : Packed} (h : b.check) :
    ∃ c, b.expand = some c ∧ ∀ ρ, Ty.sub (Term.eval ρ c.level c.lhs) (Term.eval ρ c.level c.rhs) := by
  cases e : b.expand with
  | none => simp [check,e] at h
  | some c => exact ⟨c,rfl,Certificate.sound (by simpa [check,e] using h)⟩

end Packed
end ProofSTT.Foundation.Hierarchy
