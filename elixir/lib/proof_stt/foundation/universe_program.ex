defmodule ProofSTT.Foundation.UniverseProgram do
  @moduledoc """
  Runtime inclusions at the larger level. A table names just the successful
  rows, even if the contract proof is missing or fails.
  """
  import ProofSTT.Foundation.Types,
    only: [up: 1, funs: 0, diff: 2, inter: 2, inc: 2, eqv: 2, typed: 2, not_p: 1]

  import ProofSTT.Foundation.UniverseTypes, only: [region: 0, lambda: 2]
  import ProofSTT.Foundation.OmegaTypes, only: [collect: 1, select: 2]

  @x {:var, 0}
  def base({:var, _} = x), do: {:meet, region(), x}
  def base({:neg, a}), do: {:meet, region(), {:neg, base(a)}}
  def base({:all, b}), do: {:all, base(b)}
  def base({op, a, b}), do: {op, base(a), base(b)}
  def base(t), do: t

  def succeeds(x, b), do: diff({:arr, x, b}, {:arr, x, :bot})
  def contract(a, b), do: {:meet, funs(), inter(a, succeeds(@x, b))}
  def output(f, x), do: collect(inc(up(f), succeeds(up(x), @x)))
  def table(f, a), do: lambda(a, output(up(f), @x))
  def represents(f, a, m), do: {:meet, typed(f, funs()), eqv(table(f, a), m)}
  def executable(a, m), do: {:iUnion, funs(), eqv(table(@x, up(a)), up(m))}

  def flip(x, p, q) do
    test = eqv(x, {:lit, p})
    {:join, select(test, {:lit, q}), select(not_p(test), {:lit, p})}
  end
end
