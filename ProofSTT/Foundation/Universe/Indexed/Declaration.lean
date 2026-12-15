import ProofSTT.Foundation.Universe.Indexed.Compute

/-! A finite grammar for declarations. Nonrecursive fields can be
a dependent package. The arity describes recursive positions and the
request gives the index to use at each position. -/
namespace ProofSTT.Foundation.Universe.Indexed
open Ty
open Omega (Term typed)
open Omega.Term (truth top diff inter ex squash notP imp inc eqv single every everyType
  select guard refineBy collect mu increasing valid up under)
open Omega.Check (Context Goal liftCtx extend Order Binder Derived)
universe u



structure Constructor where
  tag : String
  fields : Term
  result : Term
  arity : Term
  request : Term
  deriving DecidableEq, Repr

structure Decl where
  indices : Term
  constructors : List Constructor
  deriving DecidableEq, Repr

structure Branch where
  tag : String
  rhs : Term
  deriving DecidableEq, Repr

def Constructor.valid (n : Nat) (k : Constructor) :=
  k.fields.valid n && k.result.valid (n+1) && k.arity.valid (n+1) && k.request.valid (n+2)

def Decl.valid (n : Nat) (d : Decl) :=
  d.indices.valid n && d.constructors.all (Constructor.valid n) &&
    decide (d.constructors.map Constructor.tag).Nodup

def Decl.complete (d : Decl) (n : Nat) (bs : List Branch) :=
  decide (bs.map Branch.tag = d.constructors.map Constructor.tag) &&
    bs.all (fun b => b.rhs.valid (n+3))

def chooseBranch (bs : List Branch) (tag : String) : Term :=
  ((bs.find? (fun b => b.tag == tag)).map Branch.rhs).getD .bot

def tagTy (s : String) := Term.lit (.atom s)
def tagOf (l : Term) := projL (projR l)
def fieldOf (l : Term) := projR (projR l)
def indexedBy (i : Term) := Term.prod (.prod i top) top

def Constructor.label (k : Constructor) := Term.prod k.result (.prod (tagTy k.tag) (.var 0))
def Constructor.space (k : Constructor) := Term.iUnion k.fields k.label
def Constructor.nodeAt (k : Constructor) (p f : Term) := Term.prod (k.label.inst p) f

def alternatives (f : Constructor → Term) (ks : List Constructor) :=
  ks.foldr (fun k t => .join (f k) t) (Term.bot)
def dispatch (l : Term) (f : Constructor → Term) (ks : List Constructor) :=
  alternatives (fun k => select (inc (tagOf l) (tagTy k.tag)) (f k)) ks

/-- Only the field parameter changes in the open branch expressions.
The recursive position, children and recursive results retain their slots. -/
def replaceField : Nat → Nat → Term
  | i, n => if n = i then fieldOf (.var i) else .var n

def Decl.labels (d : Decl) := alternatives Constructor.space d.constructors
def Decl.ports (d : Decl) :=
  dispatch (.var 0) (fun k => k.arity.bind (replaceField 0)) d.constructors
def Decl.filter (d : Decl) :=
  dispatch (.var 1) (fun k => indexedBy (k.request.bind (replaceField 1))) d.constructors
def Decl.action (d : Decl) (bs : List Branch) :=
  dispatch (.var 2) (fun k => (chooseBranch bs k.tag).bind (replaceField 2)) d.constructors

def Decl.all (d : Decl) := data d.labels d.ports d.filter
def Decl.atIndex (d : Decl) (i : Term) := Term.meet d.all (indexedBy i)
def Decl.run (d : Decl) (bs : List Branch) (t : Term) := wRec d.labels d.ports (d.action bs) t
def Decl.recursor (d : Decl) (bs : List Branch) := foldFn d.labels d.ports d.filter (d.action bs)

def Constructor.kids (k : Constructor) (t : Term) := args k.arity (indexedBy k.request) t

/-- Motives under (children, fields) and (recursive results, children,
fields), with the result index recoverable from the node. -/
def Constructor.parent (k : Constructor) (p : Term) :=
  p.bind (Foundation.push (.prod k.label.up (.var 0)) (fun i => .var (i+2)))
def Constructor.parentStep (k : Constructor) (p : Term) :=
  p.bind (Foundation.push (.prod k.label.up.up (.var 1)) (fun i => .var (i+3)))

def Decl.caseGoal (d : Decl) (p : Term) (k : Constructor) :=
  every k.fields (every (k.kids (refineBy d.all p)) (k.parent p))

def Decl.stepGoal (d : Decl) (p : Term) (bs : List Branch) (k : Constructor) :=
  every k.fields (every (k.kids d.all) (every (answers k.arity p)
    (typed (chooseBranch bs k.tag) (k.parentStep p))))

def Decl.computeRHS (d : Decl) (bs : List Branch) (k : Constructor) (x f : Term) :=
  plug (chooseBranch bs k.tag) x f (lam (k.arity.inst x)
    (Term.fiber (wGraph d.labels d.ports (d.action bs)).up (app f.up (.var 0))))

end ProofSTT.Foundation.Universe.Indexed
