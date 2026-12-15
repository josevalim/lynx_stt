defmodule ProofSTT.Symbolic do
  @moduledoc """
  First-order programs as types of pairs. Unfolding a known constructor
  produces an equality of two algebraic expressions. Free arguments must
  be proved singleton by the surrounding proof.
  """
  import ProofSTT.Algebra

  @x {:var, 0}
  @y {:var, 1}

  def first(p), do: collect(some_val(top(), inc({:prod, @y, @x}, up(up(p)))))
  def second(p), do: collect(some_val(top(), inc({:prod, @x, @y}, up(up(p)))))
  defp default_nil(a), do: {:join, a, {:meet, inc(a, :bot), nil}}
  defp choose(p, a, b), do: {:join, {:meet, p, a}, {:meet, {:neg, p}, b}}
  defp tabulate(t), do: sigma(top(), t)
  defp row(p), do: fiber(up(compile(p)), @x)

  def compile(:input), do: tabulate(@x)
  def compile(nil), do: tabulate(nil)
  def compile({:atom, s}), do: tabulate({:atom, s})
  def compile(:first), do: tabulate(default_nil(first(@x)))
  def compile(:second), do: tabulate(default_nil(second(@x)))
  def compile({:pair, a, b}), do: tabulate({:prod, row(a), row(b)})
  def compile({:thenDo, a, b}), do: tabulate(fiber(up(compile(b)), row(a)))
  def compile({:ifNil, a, b}), do: tabulate(choose(inc(@x, nil), row(a), row(b)))

  def compile({:fold, z, s}) do
    test = inc(@x, {:prod, {:prod, top(), top()}, top()})
    next = {:prod, second(first(@x)), second(@x)}
    args = {:prod, first(first(@y)), {:prod, second(first(@y)), {:prod, second(@y), @x}}}
    step = some_val(fiber(@y, next), fiber(up(up(up(compile(s)))), args))
    mu(tabulate(choose(test, step, fiber(up(up(compile(z))), @x))))
  end

  def type({:pair, a, b}), do: {:prod, type(a), type(b)}
  def type({:run, p, a}), do: fiber(compile(p), type(a))
  def type(v), do: v

  def indices({:var, i}), do: [i]
  def indices({:pair, a, b}), do: indices(a) ++ indices(b)
  def indices({:run, _, a}), do: indices(a)
  def indices(_), do: []

  @doc false
  def head(:input, x), do: x
  def head(nil, _), do: nil
  def head({:atom, s}, _), do: {:atom, s}
  def head(:first, {:pair, a, _}), do: a
  def head(:second, {:pair, _, b}), do: b
  def head(p, nil) when p in [:first, :second], do: nil
  def head(p, {:atom, _}) when p in [:first, :second], do: nil
  def head({:pair, a, b}, x), do: {:pair, {:run, a, x}, {:run, b, x}}
  def head({:thenDo, a, b}, x), do: {:run, b, {:run, a, x}}
  def head({:ifNil, a, _}, nil), do: {:run, a, nil}
  def head({:ifNil, _, b}, {:atom, _} = s), do: {:run, b, s}
  def head({:ifNil, _, b}, {:pair, _, _} = s), do: {:run, b, s}

  def head({:fold, _, s} = p, {:pair, {:pair, a, b}, x}) do
    {:run, s, {:pair, a, {:pair, b, {:pair, x, {:run, p, {:pair, b, x}}}}}}
  end

  def head({:fold, z, _}, {:pair, nil, _} = x), do: {:run, z, x}
  def head({:fold, z, _}, {:pair, {:atom, _}, _} = x), do: {:run, z, x}
  def head({:fold, z, _}, nil), do: {:run, z, nil}
  def head({:fold, z, _}, {:atom, _} = x), do: {:run, z, x}
  def head(p, x), do: {:run, p, x}

  defp pass({:pair, a, b}), do: {:pair, pass(a), pass(b)}
  defp pass({:run, p, x}), do: head(p, pass(x))
  defp pass(e), do: e

  def reduce(0, e), do: e
  def reduce(n, e), do: reduce(n - 1, pass(e))
end
