import STT.Library

/-!
# Arithmetic examples: `max`

```elixir
def max(p), do: (if fst(p) <= snd(p), do: snd(p), else: fst(p))
```

The theorem: for all integers `a` and `b`, `max` maps `{(a, b)}` to some integer `m` with
`a ≤ m` and `b ≤ m`. The comparison's outcome becomes an arithmetic fact in each branch
(`cmpAtom`), and `linarith` closes the goals.
-/

namespace STT.Examples.Arith
open Ty Lib

/-- `max`. The inner function binds the outcome `c` of the comparison: in its body, `c` is
variable `0` and the pair is variable `2`. -/
def maxTm : Tm :=
  .fix (.app (.fix (.case (.var 0) (.atom "true") (.snd (.var 2)) (.fst (.var 2))))
    (.prim .le (.fst (.var 0)) (.snd (.var 0))))

theorem max_runs : Deriv.run.check [] [] (.has (.app maxTm (.pair (.int 3) (.int 5))) (.num 5)) = true := by
  decide

theorem max_runs' : Deriv.run.check [] [] (.has (.app maxTm (.pair (.int 7) (.int (-2)))) (.num 7)) = true := by
  decide

def leT (x y : Nat) : Ty := (Atom.cmp .le true x y).ty

/-- In the context `[b, a]`, the result type for an argument `p` (variable `0`): some integer
`m` with `a ≤ m` and `b ≤ m`. Inside the binder `m` is `0`, `p` is `1`, `b` is `2` and `a` is `3`. -/
def res : Ty := .big .ints (.and (.sing 0) (.and (leT 3 0) (leT 2 0)))

/-- The specification, in the context `[b : int, a : int]`. -/
def spec : Ty := (Ty.prod (.sing 1) (.sing 0)).all (Ty.tarr (.sing 0) res)

section
/-- The body context is `[x, max, b, a]`. -/
private def resB : Ty := res.rename (Ty.up Nat.succ)
/-- After binding the outcome: `[c, inner, x, max, b, a]`. -/
private def resL : Ty := resB.shift.rename (Ty.up Nat.succ)
private def inner : Ty := .and (.sing 0) (.and (leT 6 0) (leT 5 0))

/-- The pair `x` has components `a` and `b`. -/
private def pairX : Deriv := .sub (.sing 2) .var (.have (.sing 2) (.prod (.sing 5) (.sing 4)) .lookup .alg)

/-- `c = true`: then `a ≤ b`, and the result `b` is above both. -/
private def branchT : Deriv :=
  .sub (.sing 4) (.snd (.sing 5) pairX) <|
  .have (.sing 0) (.and (cmpTy .le 5 4) (.atom "true")) .lookup <|
  .have .any (leT 5 4) (.propOf 0 .alg) <|
  .have .any (leT 4 4) (.linarith [.cmp .le true 5 4] (.cmp .le true 4 4) [0, 1]) <|
  .have (.sing 4) (inner.inst 4) .alg <|
  .have (inner.inst 4) resL (.bigIntro 4 .lookup)
  .alg

/-- `c = false`: then `b < a`, and the result `a` is above both. -/
private def branchF : Deriv :=
  .sub (.sing 5) (.fst (.sing 4) pairX) <|
  .have (.sing 0) (.and (cmpTy .le 5 4) (.not (.atom "true"))) .lookup <|
  .have .any (Atom.cmp .le false 5 4).ty (.propOf 0 .alg) <|
  .have .any (leT 5 5) (.linarith [.cmp .le false 5 4] (.cmp .le true 5 5) [0, 1]) <|
  .have .any (leT 4 5) (.linarith [.cmp .le false 5 4] (.cmp .le true 4 5) [1, 1]) <|
  .have (.sing 5) (inner.inst 5) .alg <|
  .have (inner.inst 5) resL (.bigIntro 5 .lookup)
  .alg

/-- The pair `x` as integers with names, for the comparison. -/
private def compD : Deriv :=
  .cmpAtom 3 2
    (.fst (.sing 2) (.sub (.sing 0) .var (.have (.sing 0) (.prod (.sing 3) (.sing 2)) .lookup
      (.have (.sing 3) .ints .lookup
        (.have (.prod (.sing 3) (.sing 2)) (.prod (.and (.sing 3) .ints) (.sing 2)) (.prod .alg .alg) .alg)))))
    (.snd (.sing 3) (.sub (.sing 0) .var (.have (.sing 0) (.prod (.sing 3) (.sing 2)) .lookup
      (.have (.sing 2) .ints .lookup
        (.have (.prod (.sing 3) (.sing 2)) (.prod (.sing 3) (.and (.sing 2) .ints)) (.prod .alg .alg) .alg)))))

/-- The body of the inner function sees the pair `x` (variable `0`), a program value. -/
private def capD : Deriv :=
  .have .any (Ty.mem 0 (Ty.rank 0))
    (memI 0 (Ty.rank 0) (trans (.sing 0) (.prod (.sing 3) (.sing 2)) (Ty.rank 0) .lookup
      (trans (.prod (.sing 3) (.sing 2)) (.prod .ints .ints) (Ty.rank 0) (.prod .lookup .lookup) .alg)))
    .alg

def maxD : Deriv :=
  .valFix (.prod (.sing 1) (.sing 0)) res <|
  .sub (.big (cmpTy .le 3 2) resB.shift) (.letIn 1 capD compD (.case branchT branchF)) (.bigElim .alg)

/-- **`max` is an upper bound**, for all integers `a` and `b` (the context). -/
theorem max_ok : maxD.check [.ints, .ints] [] (.sub (.val maxTm) spec) = true := by decide +kernel

theorem max_sound : Sub [.ints, .ints] (.val maxTm) spec :=
  Deriv.sound maxD _ [] (.sub _ _) max_ok fun _ h => nomatch h

end

end STT.Examples.Arith
