import STT.Kernel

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

end STT
