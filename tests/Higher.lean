import Lean
import ProofSTT.Foundation.Hierarchy.Higher.Induction

/-! Compare the two source compilers before proof replay. Arithmetic
graphs are deliberately large, so send each term just once. -/
open Lean (ToJson toJson)
open ProofSTT ProofSTT.Foundation.Hierarchy
open Higher

deriving instance ToJson for ProofSTT.Expr, Val, Term

def inputs : List Term :=
  let n := Form.num (Γ := []) 5
  let m := Form.num (Γ := []) 2
  let b := Form.equal n m
  let f : Form [] (.fn .num (.fn .prop .prop)) :=
    .lam .num (.lam .prop (.implies (.equal (.var (.next .here)) (.num 5)) (.var .here)))
  [n.compile,(n.plus m).compile,(n.times m).compile,b.compile,
   f.compile,(f.app n).compile,((f.app n).app b).statement,
   (Form.every .num (.implies .absurd (.equal (.var .here) (.num 3))) : Form [] .prop).compile]

def main : IO Unit := do
  for t in inputs do
    IO.println (toJson t).compress
