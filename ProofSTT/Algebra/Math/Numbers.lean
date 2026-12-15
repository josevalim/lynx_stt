import ProofSTT.Algebra.Math.Language

/-!
Integers as differences of naturals and rationals as fractions with positive
denominators. Equality is a formula on representatives. The Lean values on
the right of the adequacy theorems are used only for the specification.
-/
namespace ProofSTT.Algebra.Math
open Arithmetic Upper

structure Z where
  pos : N
  neg : N

namespace Z
def value (x : Z) (ν : Numbers) : Int := (x.pos.value ν : Int) - (x.neg.value ν : Int)
def num (x : N) : Z := ⟨x,.zero⟩
def var (i : Nat) : Z := ⟨nv (i+1),nv i⟩
def opp (x : Z) : Z := ⟨x.neg,x.pos⟩
def add (x y : Z) : Z := ⟨.add x.pos y.pos,.add x.neg y.neg⟩
def mul (x y : Z) : Z :=
  ⟨.add (.mul x.pos y.pos) (.mul x.neg y.neg),.add (.mul x.pos y.neg) (.mul x.neg y.pos)⟩
def eq (x y : Z) : F := .eq (.add x.pos y.neg) (.add y.pos x.neg)
def less (x y : Z) : F := lt (.add x.pos y.neg) (.add y.pos x.neg)

theorem onto (z : Int) : ∃ a b : Nat, z = (a:Int) - b :=
  ⟨z.toNat,(-z).toNat,by omega⟩

theorem num_val (x : N) (ν : Numbers) : (num x).value ν = x.value ν := by
  simp [num,value,Num.value]
theorem opp_val (x : Z) (ν : Numbers) : x.opp.value ν = -x.value ν := by
  simp [opp,value]; omega
theorem add_val (x y : Z) (ν : Numbers) : (x.add y).value ν = x.value ν + y.value ν := by
  simp [add,value,Num.value]; omega
theorem mul_val (x y : Z) (ν : Numbers) : (x.mul y).value ν = x.value ν * y.value ν := by
  simp [mul,value,Num.value]; grind
theorem eq_iff (x y : Z) (ν : Numbers) (σ : Sets) :
    (x.eq y).holds ν σ ↔ x.value ν = y.value ν := by
  simp only [eq,Formula.holds,Num.value,value]; omega
theorem less_iff (x y : Z) (ν : Numbers) (σ : Sets) :
    (x.less y).holds ν σ ↔ x.value ν < y.value ν := by
  rw [less,lt_iff]
  simp only [Num.value,value]; omega

def cancel : F :=
  .allNum (.allNum (eq ((var 0).add (var 0).opp) (num .zero)))

theorem cancel_valid : Theorem cancel := by
  rw [theorem_iff,TrueInNat]
  simp [cancel,Formula.holds,eq_iff,add_val,opp_val,num_val,Num.value]
  intros; omega

end Z

structure Q where
  num : Z
  pred : N

namespace Q

def den (x : Q) : N := .succ x.pred
def value (x : Q) (ν : Numbers) := Rat.divInt (x.num.value ν) (x.den.value ν : Int)
def var (i : Nat) : Q := ⟨Z.var (i+1),nv i⟩
def code (x : Q) : N := tuple x.num.pos (tuple x.num.neg x.pred)
def all (p : F) : F := .allNum (.allNum (.allNum p))
def ex (p : F) : F := existsN (existsN (existsN p))
def lifted (x : Q) : Q := ⟨⟨up x.num.pos,up x.num.neg⟩,up x.pred⟩
def opp (x : Q) : Q := ⟨x.num.opp,x.pred⟩
def scale (x : Z) (n : N) := x.mul (Z.num n)
def common (x y : Q) : N := .add (.mul x.pred y.pred) (.add x.pred y.pred)
def add (x y : Q) : Q := ⟨(scale x.num y.den).add (scale y.num x.den),common x y⟩
def mul (x y : Q) : Q := ⟨x.num.mul y.num,common x y⟩
def eq (x y : Q) : F := (scale x.num y.den).eq (scale y.num x.den)
def less (x y : Q) : F := (scale x.num y.den).less (scale y.num x.den)

theorem positive (x : Q) (ν : Numbers) : 0 < (x.den.value ν : Int) := by
  simp [den,Num.value]

theorem nz (x : Q) (ν : Numbers) : (x.den.value ν : Int) ≠ 0 :=
  Int.ne_of_gt (positive ..)

def ofN (a b c : Nat) : Rat := Rat.divInt ((a : Int)-b) ((c+1:Nat) : Int)

theorem onto (r : Rat) : ∃ a b c, ofN a b c = r := by
  obtain ⟨a,b,e⟩ := Z.onto r.num
  have d := r.den_pos
  refine ⟨a,b,r.den-1,?_⟩
  rw [ofN,← e,Nat.sub_add_cancel d,Rat.num_divInt_den]

theorem common_val (x y : Q) (ν : Numbers) :
    ((common x y).value ν + 1 : Nat) = x.den.value ν * y.den.value ν := by
  simp [common,den,Num.value,Nat.add_mul,Nat.mul_add]; omega

theorem opp_val (x : Q) (ν : Numbers) : x.opp.value ν = -x.value ν := by
  unfold opp value
  rw [Rat.neg_divInt]
  simp only [Z.opp_val,den]

theorem add_val (x y : Q) (ν : Numbers) :
    (x.add y).value ν = x.value ν + y.value ν := by
  unfold value
  rw [Rat.divInt_add_divInt _ _ (nz _ _) (nz _ _)]
  have h : (x.add y).den.value ν = x.den.value ν * y.den.value ν := common_val ..
  rw [h,Int.natCast_mul]
  simp only [add,scale,Z.add_val,Z.mul_val,Z.num_val]

theorem mul_val (x y : Q) (ν : Numbers) :
    (x.mul y).value ν = x.value ν * y.value ν := by
  unfold value
  rw [Rat.divInt_mul_divInt]
  have h : (x.mul y).den.value ν = x.den.value ν * y.den.value ν := common_val ..
  rw [h,Int.natCast_mul]
  exact congrArg (fun z => Rat.divInt z _) (Z.mul_val _ _ _)

theorem eq_iff (x y : Q) (ν : Numbers) (σ : Sets) :
    (x.eq y).holds ν σ ↔ x.value ν = y.value ν := by
  rw [eq,Z.eq_iff,value,value,Rat.divInt_eq_divInt_iff (nz _ _) (nz _ _)]
  simp only [scale,Z.mul_val,Z.num_val]

theorem less_iff (x y : Q) (ν : Numbers) (σ : Sets) :
    (x.less y).holds ν σ ↔ x.value ν < y.value ν := by
  rw [less,Z.less_iff,value,value,Rat.lt_iff_le_and_ne,Rat.le_iff_sub_nonneg,
      Rat.divInt_sub_divInt _ _ (nz _ _) (nz _ _),
      Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos (positive ..) (positive ..)),
      Ne,Rat.divInt_eq_divInt_iff (nz _ _) (nz _ _)]
  simp only [scale,Z.mul_val,Z.num_val]
  omega

theorem lifted_val (x : Q) (ν : Numbers) (n : Nat) :
    x.lifted.value (push n ν) = x.value ν := by
  simp only [value,lifted,Z.value,den,Num.value,up_val]

theorem var_val (a b c : Nat) (ν : Numbers) :
    (var 0).value (push c (push b (push a ν))) = ofN a b c := rfl

theorem all_iff (p : F) (ν : Numbers) (σ : Sets) :
    (all p).holds ν σ ↔ ∀ a b c, p.holds (push c (push b (push a ν))) σ := Iff.rfl

theorem ex_iff (p : F) (ν : Numbers) (σ : Sets) :
    (ex p).holds ν σ ↔ ∃ a b c, p.holds (push c (push b (push a ν))) σ := by
  simp only [ex,existsN_iff]

def distribute : F :=
  let x := var 6
  let y := var 3
  let z := var 0
  all (all (all (eq (x.mul (y.add z)) ((x.mul y).add (x.mul z)))))

theorem distribute_valid : Theorem distribute := by
  rw [theorem_iff,TrueInNat]
  simp only [distribute,all_iff,eq_iff,mul_val,add_val,Rat.mul_add]
  intros
  trivial

end Q
end ProofSTT.Algebra.Math
