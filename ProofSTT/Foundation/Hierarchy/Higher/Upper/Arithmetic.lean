import ProofSTT.Foundation.Hierarchy.Higher.Upper.Binding

/-! Translate the existing standard second-order arithmetic syntax
compositionally. The base domain codes can then use its verified formulas
for valid values, application, runtime errors and successful results. -/
namespace ProofSTT.Foundation.Hierarchy.Higher.Reverse
open Algebra.Arithmetic

abbrev NatEnv (Γ : List Kind) := Nat → Form Γ .num
abbrev SetEnv (Γ : List Kind) := Nat → Form Γ (.fn .num .prop)

variable {Γ : List Kind}

def number (e : NatEnv Γ) : Num → Form Γ .num
  | .var n => e n
  | .zero => .num 0
  | .succ x => .succ (number e x)
  | .add x y => .plus (number e x) (number e y)
  | .mul x y => .times (number e x) (number e y)

def arith {Γ} (e : NatEnv Γ) (s : SetEnv Γ) : Formula → Form Γ .prop
  | .falsum => .absurd
  | .eq x y => .equal (number e x) (number e y)
  | .mem x i => .app (s i) (number e x)
  | .imp x y => .implies (arith e s x) (arith e s y)
  | .allNum p => .every .num (arith (push (.var .here) (fun n => (e n).up))
      (fun i => (s i).up) p)
  | .allSet p => .every (.fn .num .prop) (arith (fun i => (e i).up)
      (push (.var .here) (fun i => (s i).up)) p)

variable (ν : Values Γ) (e : NatEnv Γ) (s : SetEnv Γ)

theorem number_value (t : Num) :
    (number e t).value ν = t.value (fun n => (e n).value ν) := by
  induction t <;> simp only [number,Form.value,Num.value, *] <;> rfl

theorem arith_iff (p : Formula) :
    (arith e s p).value ν ↔ p.holds (fun n => (e n).value ν) (fun i => (s i).value ν) := by
  induction p generalizing Γ with
  | falsum => rfl
  | eq | mem => simp only [arith,Form.value,Formula.holds,number_value]
  | imp p q l r => exact imp_congr (l ..) (r ..)
  | allNum p ih =>
    rw [arith,Form.value,Formula.holds]
    refine forall_congr' fun n => ?_
    rw [ih]
    simp only [Form.value_up]
    have h : (fun i => (push (Form.var .here) (fun j => (e j).up) i).value
        (extendEnv (a := .num) ν n)) = Algebra.push n (fun j => (e j).value ν) := by
      funext i; cases i with
      | zero => rfl
      | succ i => exact Form.value_up ..
    rw [h]
  | allSet p ih =>
    rw [arith,Form.value,Formula.holds]
    refine forall_congr' fun S => ?_
    rw [ih]
    simp only [Form.value_up]
    have h : (fun i => (push (Form.var .here) (fun j => (s j).up) i).value
        (extendEnv (a := .fn .num .prop) ν S)) = Algebra.push S (fun j => (s j).value ν) := by
      funext i; cases i with
      | zero => rfl
      | succ i => exact Form.value_up ..
    rw [h]

open Algebra.Upper (value nv pairV functionTag terminates)

def runtime (e : NatEnv Γ) (p : Formula) := arith e (fun _ => .lam .num .absurd) p

theorem runtime_iff (p : Formula) :
    (runtime e p).value ν ↔ p.holds (fun n => (e n).value ν) (fun _ => Ty.empty) :=
  arith_iff ..

def isValue (x : Form Γ .num) := runtime (fun _ => x) (Algebra.Upper.isVal (nv 0))
def callableF (x : Form Γ .num) := runtime (fun _ => x) (functionTag 0)
def pairF (x y : Form Γ .num) := number (push x (fun _ => y)) (pairV (nv 0) (nv 1))
def errorF (f x : Form Γ .num) := runtime (push f (fun _ => x)) (Upper.fails (nv 0) (nv 1))
def resultF (f x y : Form Γ .num) := runtime (push f (push x (fun _ => y)))
  (terminates (nv 0) (nv 1) (nv 2))

theorem isValue_iff (x : Form Γ .num) :
    (isValue x).value ν ↔ ∃ v, x.value ν = value v := by
  rw [isValue,runtime_iff,Algebra.Upper.isVal_iff]; rfl

variable {x y f : Form Γ .num} {X Y F : Val}
theorem pairF_value (l : x.value ν = value X) (r : y.value ν = value Y) :
    (pairF x y).value ν = value (.cons X Y) := by
  rw [pairF,number_value,pairV,Algebra.Upper.key_val,Algebra.Upper.tuple_val]
  simp only [Num.value,push,l,r]; rfl

theorem callableF_iff (h : f.value ν = value F) : (callableF f).value ν ↔ callable F := by
  rw [callableF,runtime_iff]
  exact Algebra.Upper.functionTag_iff _ _ 0 _ h

theorem errorF_iff (h : f.value ν = value F) (l : x.value ν = value X) :
    (errorF f x).value ν ↔ Execution.Fails (.call F X) := by
  rw [errorF,runtime_iff]
  exact Upper.fails_iff (f := nv 0) (x := nv 1) _ _ h l

theorem resultF_iff (h : f.value ν = value F) (l : x.value ν = value X)
    (r : y.value ν = value Y) : (resultF f x y).value ν ↔ (Cmd.call F X).Runs Y := by
  rw [resultF,runtime_iff]
  exact Algebra.Upper.terminates_iff (f := nv 0) (a := nv 1) (y := nv 2) _ _ h l r

end ProofSTT.Foundation.Hierarchy.Higher.Reverse
