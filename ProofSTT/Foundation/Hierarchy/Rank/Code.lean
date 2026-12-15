import ProofSTT.Foundation.Hierarchy.Truth.Interpreter
import ProofSTT.Algebra.Upper.Coding

/-!
A quote of an expression at any finite rank fits in a runtime value.
Binder levels are part of the quote. Literal values appear unchanged,
so that interpreting a code requires no reflection on closure source.
-/
namespace ProofSTT.Foundation.Hierarchy.Rank
open Truth

def code : Term → Val
  | .bot => unary 0 .nil
  | .lit v => unary 1 v
  | .var n => unary 2 (T.encode n)
  | .neg t => unary 3 (code t)
  | .all j b => binary 4 (T.encode j) (code b)
  | .join a b => binary 5 (code a) (code b)
  | .meet a b => binary 6 (code a) (code b)
  | .prod a b => binary 7 (code a) (code b)
  | .arr a b => binary 8 (code a) (code b)
  | .iUnion j a b => binary 9 (T.encode j) (.cons (code a) (code b))
  | .box a => unary 10 (code a)

def parse : Val → Term
  | .cons k v =>
    match index k with
    | 0 => .bot
    | 1 => .lit v
    | 2 => .var (index v)
    | 3 => .neg (parse v)
    | 10 => .box (parse v)
    | t+4 => match v with
      | .cons a b =>
        match t with
        | 0 => .all (index a) (parse b)
        | 1 => .join (parse a) (parse b)
        | 2 => .meet (parse a) (parse b)
        | 3 => .prod (parse a) (parse b)
        | 4 => .arr (parse a) (parse b)
        | _ => match b with
          | .cons x y => .iUnion (index a) (parse x) (parse y)
          | _ => .bot
      | _ => .bot
  | _ => .bot

@[simp] theorem parse_code (t : Term) : parse (code t) = t := by
  induction t <;> simp [code,unary,binary,parse, *]

def number (t : Term) := Algebra.Upper.value (code t)
theorem number_inj {a b : Term} (h : number a = number b) : a = b := by
  simpa using congrArg parse ((Algebra.Upper.value_eq ..).mp h)

end ProofSTT.Foundation.Hierarchy.Rank
