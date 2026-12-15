import ProofSTT.Algebra.Math.Lambda

/-! The six mutually dependent judgments as a single set of tagged tuples.
Each judgment holds exactly when every set closed under its rules contains
the corresponding tuple. -/
namespace ProofSTT.Algebra.Math.Lambda
open Upper

abbrev Facts := Ty Nat

def simpleAt (S : Facts) (t : Expr) := S (pack 0 (expr t))
def lookupAt (S : Facts) (g : Expr) (i : Nat) (a : Expr) :=
  S (pack 1 (pack (expr g) (pack i (expr a))))
def typedAt (S : Facts) (g e a : Expr) :=
  S (pack 2 (pack (expr g) (pack (expr e) (expr a))))
def finalAt (S : Facts) (e : Expr) := S (pack 3 (expr e))
def replaceAt (S : Facts) (i : Nat) (x b c : Expr) :=
  S (pack 4 (pack i (pack (expr x) (pack (expr b) (expr c)))))
def stepAt (S : Facts) (e f : Expr) := S (pack 5 (pack (expr e) (expr f)))

structure Rules (S : Facts) : Prop where
  unit : simpleAt S .nil
  arr (a b) : simpleAt S a → simpleAt S b → simpleAt S (.app a b)
  here (a g) : lookupAt S (.cons a g) 0 a
  there (g i a b) : lookupAt S g i a → lookupAt S (.cons b g) (i+1) a
  var (g i a) : lookupAt S g i a → typedAt S g (.var i) a
  nil (g) : typedAt S g .nil .nil
  lam (g a b c) : simpleAt S a → typedAt S (.cons a g) b c → typedAt S g (.lam b) (.app a c)
  app (g f a b x) : typedAt S g f (.app a b) → typedAt S g x a → typedAt S g (.app f x) b
  done : finalAt S .nil
  value (b) : finalAt S (.lam b)
  hit (i x) : replaceAt S i x (.var i) x
  before (i x j) : j < i → replaceAt S i x (.var j) (.var j)
  after (i x j) : i < j+1 → replaceAt S i x (.var (j+1)) (.var j)
  empty (i x) : replaceAt S i x .nil .nil
  under (i x b c) : replaceAt S (i+1) x b c → replaceAt S i x (.lam b) (.lam c)
  args (i x f g a b) : replaceAt S i x f g → replaceAt S i x a b →
    replaceAt S i x (.app f a) (.app g b)
  beta (x b c) : finalAt S x → replaceAt S 0 x b c → stepAt S (.app (.lam b) x) c
  left (f g x) : stepAt S f g → stepAt S (.app f x) (.app g x)
  right (f x y) : finalAt S f → stepAt S x y → stepAt S (.app f x) (.app f y)

namespace Rules
variable {S : Facts} (r : Rules S)
include r

theorem simple {t} (h : Simple t) : simpleAt S t := by
  induction h with
  | unit => exact r.unit
  | arr _ _ i j => exact r.arr _ _ i j

theorem lookup {g i a} (h : Lookup g i a) : lookupAt S g i a := by
  induction h with
  | here => exact r.here _ _
  | there _ k => exact r.there _ _ _ _ k

theorem typed {g e a} (h : Typed g e a) : typedAt S g e a := by
  induction h with
  | var u => exact r.var _ _ _ (r.lookup u)
  | unit => exact r.nil _
  | lam s _ k => exact r.lam _ _ _ _ (r.simple s) k
  | app _ _ i j => exact r.app _ _ _ _ _ i j

theorem final {e} (h : Final e) : finalAt S e := by
  cases h with
  | unit => exact r.done
  | lam => exact r.value _

theorem replace {i x b c} (h : Replace i x b c) : replaceAt S i x b c := by
  induction h with
  | hit => exact r.hit _ _
  | before k => exact r.before _ _ _ k
  | after k => exact r.after _ _ _ k
  | unit => exact r.empty _ _
  | lam _ k => exact r.under _ _ _ _ k
  | app _ _ i j => exact r.args _ _ _ _ _ _ i j

theorem step {e f} (h : Step e f) : stepAt S e f := by
  induction h with
  | beta k l => exact r.beta _ _ _ (r.final k) (r.replace l)
  | left _ k => exact r.left _ _ _ k
  | right u _ k => exact r.right _ _ _ (r.final u) k

end Rules

def outcomes : Facts := fun n =>
  (∃ t, n = pack 0 (expr t) ∧ Simple t) ∨
  (∃ g i a, n = pack 1 (pack (expr g) (pack i (expr a))) ∧ Lookup g i a) ∨
  (∃ g e a, n = pack 2 (pack (expr g) (pack (expr e) (expr a))) ∧ Typed g e a) ∨
  (∃ e, n = pack 3 (expr e) ∧ Final e) ∨
  (∃ i x b c, n = pack 4 (pack i (pack (expr x) (pack (expr b) (expr c)))) ∧ Replace i x b c) ∨
  (∃ e f, n = pack 5 (pack (expr e) (expr f)) ∧ Step e f)

theorem simple_iff (t) : simpleAt outcomes t ↔ Simple t := by simp [simpleAt,outcomes]
theorem lookup_iff (g i a) : lookupAt outcomes g i a ↔ Lookup g i a := by
  simp [lookupAt,outcomes,and_assoc]
theorem typed_iff (g e a) : typedAt outcomes g e a ↔ Typed g e a := by
  simp [typedAt,outcomes,and_assoc]
theorem final_iff (e) : finalAt outcomes e ↔ Final e := by simp [finalAt,outcomes]
theorem replace_iff (i x b c) : replaceAt outcomes i x b c ↔ Replace i x b c := by
  simp [replaceAt,outcomes,and_assoc]
theorem step_iff (e f) : stepAt outcomes e f ↔ Step e f := by simp [stepAt,outcomes,and_assoc]

theorem outcomes_closed : Rules outcomes := by
  constructor <;> simp only [simple_iff,lookup_iff,typed_iff,final_iff,replace_iff,step_iff]
  · exact .unit
  · exact fun _ _ => Simple.arr
  · exact fun _ _ => .here
  · exact fun _ _ _ _ => Lookup.there
  · exact fun _ _ _ => Typed.var
  · exact fun _ => .unit
  · exact fun _ _ _ _ => Typed.lam
  · exact fun _ _ _ _ _ => Typed.app
  · exact .unit
  · exact fun _ => .lam
  · exact fun _ _ => .hit
  · exact fun _ _ _ => Replace.before
  · exact fun _ _ _ => Replace.after
  · exact fun _ _ => .unit
  · exact fun _ _ _ _ => Replace.lam
  · exact fun _ _ _ _ _ _ => Replace.app
  · exact fun _ _ _ => Step.beta
  · exact fun _ _ _ => Step.left
  · exact fun _ _ _ => Step.right

end ProofSTT.Algebra.Math.Lambda
