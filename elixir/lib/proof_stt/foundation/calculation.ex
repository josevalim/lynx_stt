defmodule ProofSTT.Foundation.Calculation do
  @moduledoc """
  Checked symbolic evaluation of structural programs in the ranked syntax.
  Every intermediate step is carried in the certificate. Only the expanded
  algebraic terms occur in conclusions and obligations.
  """
  alias ProofSTT.Foundation.Ranked, as: R
  alias ProofSTT.Symbolic
  @truth {:lit, nil}

  # Only the pure fragment of the older arithmetic graph compiler is used.
  # Each old contract with empty codomain is an emptiness test.
  defp erase({:arr, a, :bot}), do: {:iUnion, 0, R.inc(0, erase(a), :bot), R.top()}
  defp erase({:all, b}), do: {:all, 0, erase(b)}
  defp erase({:neg, b}), do: {:neg, erase(b)}
  defp erase({op, a, b}) when op in [:prod, :join, :meet], do: {op, erase(a), erase(b)}
  defp erase({:var, _} = x), do: x
  defp erase({:atom, _} = a), do: {:lit, a}
  defp erase(nil), do: R.truth()
  defp erase(:bot), do: :bot

  def apply_program(p, x), do: R.fiber(0, erase(Symbolic.compile(p)), x)

  def expand(_, nil), do: @truth
  def expand(_, {:atom, _} = a), do: {:lit, a}
  def expand(args, {:var, n}), do: Enum.at(args, n, @truth)
  def expand(args, {:pair, a, b}), do: {:prod, expand(args, a), expand(args, b)}
  def expand(args, {:run, p, a}), do: apply_program(p, expand(args, a))

  def next({:pair, a, b}), do: {:pair, next(a), next(b)}

  def next({:run, p, x} = t) do
    case Symbolic.head(p, x) do
      ^t -> {:run, p, next(x)}
      y -> y
    end
  end

  def next(t), do: t

  defp chain?(x, y, []), do: next(x) == y
  defp chain?(x, y, [t | ts]), do: next(x) == t and chain?(t, y, ts)

  def premises({:singleton, p, x}, {s, g, 0, @truth, b}) do
    if b == R.single(0, apply_program(p, x)), do: [{s, g, 0, @truth, R.single(0, x)}], else: :fail
  end

  def premises({:reduce, x, y, via, args}, {s, g, 0, @truth, b}) do
    count = length(args)
    indices = Symbolic.indices(x) ++ Symbolic.indices(y)

    if Enum.all?(indices, &(&1 < count)) and chain?(x, y, via) and
         b == R.eqv(0, expand(args, x), expand(args, y)) do
      Enum.map(args, &{s, g, 0, @truth, R.single(0, &1)})
    else
      :fail
    end
  end

  def premises(_, _), do: :fail
end
