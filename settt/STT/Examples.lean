import STT.Library

/-!
# Examples

Derivations checked by `decide`.
-/

namespace STT.Examples
open Ty Lib

/-! ## Inclusions decided by the algorithm -/

def listOf (A : Ty) : Ty := .mu (.or (.atom "nil") (.prod (A.trename Nat.succ) (.tvar 0)))

/-- Lists are covariant, by the memoized algorithm (an induction on the depth of pairs). -/
theorem list_covariant : Deriv.alg.check [] [] (.sub (listOf .ints) (listOf .any)) = true := by decide

/-- An intersection of arrows is an arrow to the intersection. -/
theorem arrow_inter :
    Deriv.alg.check [] [] (.sub (.and (.arr .ints .atoms) (.arr .ints (.atom "a")))
      (.arr .ints (.atom "a"))) = true := by decide

/-! ## Equality is symmetric -/

def eqSymm : Ty := .all .any (.all .any (imp (eqP 1 0) (eqP 0 1)))

/-- `x = y → y = x`. Inside, the hypothesis is variable `0`, `y` is `1` and `x` is `2`. -/
def eqSymmD : Deriv :=
  allI .any (.all .any (imp (eqP 1 0) (eqP 0 1))) <|
  allI .any (imp (eqP 1 0) (eqP 0 1)) <|
  impI (eqP 1 0) (eqP 0 1) <|
  .have .any (eqP 2 1) (.hyp 0) <|
  .have (eqP 2 1) (eqP 1 2)
    (.bigElim (.bigIntro 0 (.have (.sing 0) (.and (.sing 3) (.sing 2)) .lookup .alg)))
  .alg

theorem eqSymm_ok : eqSymmD.check [] [] (.sub .any eqSymm) = true := by decide

/-! ## Leibniz rewriting -/

def leibniz : Ty := .all .any (.all .any (imp (eqP 1 0) (imp (.mem 1 .ints) (.mem 0 .ints))))

/-- `x = y → x ∈ int → y ∈ int`. Inside, `x ∈ int` is variable `0`, `x = y` is `1`, `y` is `2`
and `x` is `3`. Singletons are atoms, so `x = y` gives `{x} ≤ {y}`, which rewrites `x ∈ int`. -/
def leibnizD : Deriv :=
  allI .any (.all .any (imp (eqP 1 0) (imp (.mem 1 .ints) (.mem 0 .ints)))) <|
  allI .any (imp (eqP 1 0) (imp (.mem 1 .ints) (.mem 0 .ints))) <|
  impI (eqP 1 0) (imp (.mem 1 .ints) (.mem 0 .ints)) <|
  impI (.mem 2 .ints) (.mem 1 .ints) <|
  .have (.sing 3) (.sing 2)
    (.have .any (eqP 3 2) (.hyp 1) (.have (.and (.sing 3) (.mem 3 (.sing 2))) (.sing 2) (.singAtom 3) .alg)) <|
  .have .any (.mem 3 .ints) (.hyp 0) <|
  .have (.mem 3 .ints) (.mem 2 .ints) (.rewrite (.mem 0 .ints) 3 2 (.have (.sing 3) (.sing 2) .alg .alg))
  .alg

theorem leibniz_ok : leibnizD.check [] [] (.sub .any leibniz) = true := by decide

/-! ## Comprehension -/

/-- There is a set of level 0 whose members are exactly the integers. -/
def intSet : Ty := .big (.univ 0) (.and (.le (.el 0) Ty.ints.shift) (.le Ty.ints.shift (.el 0)))

theorem intSet_ok : (Deriv.compr 0 .ints .alg).check [] [] (.sub .any intSet) = true := by decide

/-- The set of all sets of level 0 is itself a set, of level 1. -/
def univSet : Ty := .big (.univ 1) (.and (.le (.el 0) (Ty.univ 0).shift) (.le (Ty.univ 0).shift (.el 0)))

theorem univSet_ok : (Deriv.compr 1 (.univ 0) .univRank).check [] [] (.sub .any univSet) = true := by
  decide

/-! ## A function with a dependent type -/

/-- The identity function. -/
def idTm : Tm := .fix (.var 0)

/-- Every value is accessible for the empty relation. -/
def accAll : Ty := Ty.acc .any .empty

def accAllD : Deriv :=
  let body : Ty := .and (.sing 0) (.le (.and .any .empty) accAll)
  let X : Ty := .diff (.and .any .empty) accAll
  trans .any (.big .any (.sing 0)) accAll .selfBig <|
  .bigElim <|
  .have (.sing 0) body
    (.have X.ne .empty (.bigElim (.absurd 0 (.have (.sing 0) X.shift .lookup .alg))) .alg) <|
  .have body (.big .any body) (.bigIntro 0 .alg) <|
  .have (.big .any body) accAll .fold
  .alg

/-- `id : Π x : 1. {x}`: the identity returns its argument. -/
theorem id_ok : (Deriv.fix .any .empty (.sing 0) 0 .alg accAllD .var).check [] [] (.has idTm (Ty.pi .any (.sing 0))) = true := by
  decide

/-! ## Verifying a recursive program from outside -/

/-- Unary naturals. -/
def natTy : Ty := .mu (.or (.atom "z") (.prod (.atom "s") (.tvar 0)))

/-- `toInt(:z) = 0` and `toInt({:s, n}) = 1 + toInt(n)`. -/
def toIntTm : Tm :=
  .fix (.case (.var 0) (.atom "z") (.int 0) (.prim .add (.int 1) (.app (.var 1) (.snd (.var 0)))))

/-- `toInt` runs. -/
theorem toInt_two :
    Deriv.run.check [] [] (.has (.app toIntTm (.pair (.atom "s") (.pair (.atom "s") (.atom "z")))) (.num 2)) =
      true := by decide

section toInt
/-- The constant `toInt`. -/
private def f : Ty := .val toIntTm
/-- The property: `toInt` maps `x` (variable `0`) to an integer. -/
private def T : Ty := Ty.tarr (.sing 0) .ints
private def P : Ty := Ty.le f T
/-- The naturals with the property. -/
private def R : Ty := .big natTy (.and (.sing 0) P)

/-- `R ≤ nat`. -/
private def rLeNat : Deriv := .bigElim (.have (.sing 0) natTy .lookup .alg)

/-- Base case. In the context `[:z]`, the body is typed at the element, with the function
known by its constant. The second branch is dead. -/
private def bodyZ : Deriv :=
  .case (.sub (.num 0) .int .alg)
    (.absurd 0 (.have (.sing 0) (.and (.sing 2) (.not (.atom "z"))) .lookup
      (.have (.sing 2) (.atom "z") .lookup .alg)))

private def dZ : Deriv :=
  trans (.atom "z") (.big (.atom "z") (.sing 0)) R .selfBig <|
  .bigElim <|
  .have .any P (leI f T (allE f (.sing 0) T 0 (.valFix (.sing 0) .ints bodyZ) .alg)) <|
  .have (.and (.sing 0) P) R (.bigIntro 0 (.have (.sing 0) (.atom "z") .lookup .alg))
  .alg

/-- Step. In the context `[p : {:s} × {m}, m : R]`, the body's recursive call on `snd x = m` is
typed by the induction hypothesis, a fact about the constant. -/
private def bodyS : Deriv :=
  .case
    (.absurd 0 (.have (.sing 0) (.and (.sing 2) (.atom "z")) .lookup .alg))
    (.arith (.sub (.num 1) .int .alg)
      (.app (.sing 3)
        (.sub (.sing 1) .var (.have (.sing 1) f .lookup .alg))
        (.snd (.atom "s")
          (.sub (.sing 0) .var (.have (.sing 0) (.and (.sing 2) (.not (.atom "z"))) .lookup .alg)))))

private def dS : Deriv :=
  trans (.prod (.atom "s") R) (.big R (.prod (.atom "s") (.sing 0))) R .prodEtaR <|
  .bigElim <|
  trans (.prod (.atom "s") (.sing 0)) (.big (.prod (.atom "s") (.sing 0)) (.sing 0)) R .selfBig <|
  .bigElim <|
  .have (.sing 1) R .lookup <|
  .have .any (P.inst 1) (.unpack 1 natTy P .alg) <|
  .have f (Ty.tarr (.sing 1) .ints) (leE f (Ty.tarr (.sing 1) .ints) .alg) <|
  .have (.sing 0) (.prod (.atom "s") (.sing 1)) .lookup <|
  .have (.prod (.atom "s") (.sing 1)) (.prod (.atom "s") natTy) (.prod .alg .alg) <|
  .have (.sing 0) natTy .alg <|
  .have .any P (leI f T (allE f (.sing 0) T 0 (.valFix (.sing 0) .ints bodyS) .alg)) <|
  .have (.and (.sing 0) P) R (.bigIntro 0 .alg)
  .alg

/-- `toInt` maps every natural to an integer: `toInt ∈ ⋂ n : nat. {n} → int`. -/
def toIntD : Deriv :=
  .have R natTy rLeNat <|
  .have natTy R (.park (.have (.atom "z") R dZ (.have (.prod (.atom "s") R) R dS .alg))) <|
  .have (.and f (.big natTy (.not T))) (.big natTy (.and f (.not T))) (.distrib f natTy (.not T)) <|
  .have (.big natTy (.and f (.not T))) .empty
    (.bigElim <|
      .have (.sing 0) natTy .lookup <|
      .have .any P (.unpack 0 natTy P .alg) <|
      .have f T (leE f T .alg)
      .alg)
  .alg

theorem toInt_ok : toIntD.check [] [] (.sub f (natTy.all T)) = true := by decide +kernel

/-- The semantic statement: for every natural `n`, `toInt n` returns an integer. -/
theorem toInt_total : Sub [] (.val toIntTm) (natTy.all (Ty.tarr (.sing 0) .ints)) :=
  Deriv.sound toIntD [] [] (.sub _ _) toInt_ok fun _ h => nomatch h

end toInt

end STT.Examples
