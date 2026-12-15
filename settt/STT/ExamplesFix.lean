import STT.Library

/-!
# Fixpoint induction: a function that may not terminate

`down n = if n == 0 then :done else down (n - 2)` returns `:done` whenever it returns. It loops
on odd and negative numbers, so it has no total type; fixpoint induction types it partially,
as Elixir's checker would.
-/

namespace STT

def downTm : Tm :=
  .fix (.case (.prim .eqv (.var 0) (.int 0)) (.atom "true") (.atom "done")
    (.app (.var 1) (.prim .sub (.var 0) (.int 2))))

def downD : Deriv :=
  .fixInd .ints (.atom "done") .alg <|
    .caseP (.ofHas .atom) <|
      .appP .ints (.ofHas (.sub (.sing 1) .var .lookup)) <|
        .ofHas (.arith (.sub (.sing 0) .var .lookup) (.sub (.num 2) .int .alg))

theorem down_ok : downD.check [] [] (.sub (.val downTm) (.arr .ints (.atom "done"))) = true := by
  decide +kernel

/-- Every result of `down` on an integer is `:done`. -/
theorem down_partial : Sub [] (.val downTm) (.arr .ints (.atom "done")) :=
  Deriv.sound downD [] [] (.sub _ _) down_ok fun _ h => nomatch h

/-! ## A codomain with closures

`iter (n, g) = if n == 0 then g else iter (n - 1, g)` returns a function. It loops on negative
numbers. Its codomain `int → int` contains closures, so the closure-free rule does not apply; it
is admissible. -/

def iterTm : Tm :=
  .fix (.case (.prim .eqv (.fst (.var 0)) (.int 0)) (.atom "true")
    (.snd (.var 0))
    (.app (.var 1) (.pair (.prim .sub (.fst (.var 0)) (.int 1)) (.snd (.var 0)))))

def iterA : Ty := .prod .ints (.arr .ints .ints)

def iterD : Deriv :=
  .fixInd iterA (.arr .ints .ints) .alg <|
    .caseP (.sndP .ints (.ofHas (.sub (.sing 0) .var .lookup))) <|
      .appP iterA (.ofHas (.sub (.sing 1) .var .lookup)) <|
        .pairP (.ofHas (.arith (.fst (.arr .ints .ints) (.sub (.sing 0) .var .lookup)) (.sub (.num 1) .int .alg)))
          (.sndP .ints (.ofHas (.sub (.sing 0) .var .lookup)))

theorem iter_ok : iterD.check [] [] (.sub (.val iterTm) (.arr iterA (.arr .ints .ints))) = true := by
  decide +kernel

/-- Every result of `iter` on an integer and a function from integers to integers is a function
from integers to integers. -/
theorem iter_partial : Sub [] (.val iterTm) (.arr iterA (.arr .ints .ints)) :=
  Deriv.sound iterD [] [] (.sub _ _) iter_ok fun _ h => nomatch h

/-! ## A dependent codomain

`same x = if x == 0 then x else same x` returns its argument whenever it returns (it loops on
every other integer): `same ∈ ⋂ x : int. {x} → {x}`. The recursive call is typed by the
specification of the function at the argument. -/

def sameTm : Tm :=
  .fix (.case (.prim .eqv (.var 0) (.int 0)) (.atom "true") (.var 0) (.app (.var 1) (.var 0)))

def sameD : Deriv :=
  .fixIndDep .ints (.sing 0) <|
    .caseP (.ofHas .var) <|
      .appP (.sing 0)
        (.ofHas (.sub (.sing 1) .var (Lib.allE (.sing 1) .ints (.arr (.sing 0) (.sing 0)) 0 .lookup .lookup)))
        (.ofHas .var)

theorem same_ok : sameD.check [] [] (.sub (.val sameTm) (Ty.all .ints (.arr (.sing 0) (.sing 0)))) = true := by
  decide +kernel

/-- Every result of `same` on an integer is that integer. -/
theorem same_partial : Sub [] (.val sameTm) (Ty.all .ints (.arr (.sing 0) (.sing 0))) :=
  Deriv.sound sameD [] [] (.sub _ _) same_ok fun _ h => nomatch h

/-- Lists of functions are admissible codomains; types whose recursion goes through an arrow are
not, since the recursion must go through pairs. -/
example : (Ty.mu (.or (.atom "nil") (.prod (.arr .ints .ints) (.tvar 0)))).adm = true := by decide
example : (Ty.mu (.or (.atom "nil") (.arr .ints (.tvar 0)))).adm = false := by decide

/-- Singletons, complements of arrows into down-closed types, and complements of products. -/
example : (Ty.sing 0).adm = true := by decide
example : (Ty.not (.arr .ints .ints)).adm = true := by decide
example : (Ty.not (.prod (.arr .ints .ints) .ints)).adm = true := by decide
/-- Not admissible, by necessity: the complement of a singleton (the limit may equal it). -/
example : (Ty.not (.sing 0)).adm = false := by decide

end STT
