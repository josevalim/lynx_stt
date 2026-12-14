import ProofSTT.Trees

/-! A small typed expression language as two semantic types of the same raw
trees. The evaluator's result carrier depends on the type index. -/
namespace ProofSTT.Indexed
open Ty

inductive SortTag where
  | num | flag

def Result : SortTag → Type
  | .num => Nat
  | .flag => Bool

inductive Label where
  | lit (n : Nat)
  | zeroTest
  | choose

def Input : Label → Type
  | .lit _ => Empty
  | .zeroTest => Unit
  | .choose => Option Bool

def syntaxOf : Schema SortTag Input where
  label i
    | .lit _ => i = .num
    | .zeroTest => i = .flag
    | .choose => True
  child i
    | .lit _ => Empty.elim
    | .zeroTest => fun _ => .num
    | .choose => fun p => match p with
      | none => .flag
      | some _ => i

abbrev Term (i : SortTag) := (syntaxOf.fiber i).El

def lit (n : Nat) : Term .num := syntaxOf.make .num (.lit n) rfl (fun p => Empty.elim p)
def zeroTest (t : Term .num) : Term .flag := syntaxOf.make .flag .zeroTest rfl (fun _ => t)
def choose {i : SortTag} (test : Term .flag) (t f : Term i) : Term i :=
  syntaxOf.make i .choose trivial (fun p => match p with
    | none => test
    | some true => t
    | some false => f)

def eval (i : SortTag) (e : Term i) : Result i :=
  syntaxOf.elim (fun j _ => Result j) (fun j s ok _ ih => by
    cases s with
    | lit n =>
      change j = .num at ok
      subst j
      exact n
    | zeroTest =>
      change j = .flag at ok
      subst j
      exact Nat.beq (ih ()) 0
    | choose => exact cond (ih none) (ih (some true)) (ih (some false))) i e

theorem computed : eval .num (choose (zeroTest (lit 0)) (lit 42) (lit 7)) = (42 : Nat) := rfl
theorem no_flag_literal (n : Nat) : (∼ₜ syntaxOf.atIndex .flag) (lit n).val :=
  fun h => nomatch (show SortTag.flag = .num from ((syntaxOf.node_iff
    (s := .lit n) (i := .flag) (f := fun p => (Empty.elim p : Term _).val)).mp h).1)
end ProofSTT.Indexed
