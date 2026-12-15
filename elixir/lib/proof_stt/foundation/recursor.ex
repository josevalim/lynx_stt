defmodule ProofSTT.Foundation.Recursor do
  @moduledoc """
  Dependent recursion into any fixed rank. The step uses variable 0
  for the previous result and variable 1 for the predecessor. All
  operations build ordinary ranked terms. The two graph inclusions
  are generated locally with the existing positivity proof builder.
  """
  alias ProofSTT.Foundation.{Higher, LevelProof}
  import ProofSTT.Foundation.Ranked
  @x {:var, 0}
  @one {:var, 1}

  defp emit(j, x, a), do: {:iUnion, j, a, pack(0, j, up(x), @x)}
  defp out(j, g, x), do: collect(j, inc(j, pack(0, j, up(x), @x), up(g)))
  defp succ(x), do: {:prod, truth(), x}

  def layer(j, z, s) when is_integer(j) and j >= 0 do
    first = emit(j, truth(), up(z))
    next = emit(j, succ(@one), under_two(s))
    tail = {:iUnion, j, out(j, @one, @x), next}
    {:join, first, {:iUnion, 0, Higher.carrier(:num), tail}}
  end

  def compute(j, z, s, n) do
    {:ok, graph} = recursive(j, layer(j, z, s))
    out(j, graph, n)
  end

  def function(j, z, s),
    do: lambda(0, j, Higher.carrier(:num), compute(j, up(z), under_two(s), @x))

  def statement(j, b, z, s) do
    t = mixed_pi(0, j, Higher.carrier(:num), b)
    typed(j + 1, function(j, z, s), t)
  end

  def nil_at(i) when is_integer(i) and i >= 0,
    do: Enum.reduce(1..i//1, truth(), fn _, a -> box(a) end)

  def vector_step(i, a), do: box({:prod, up(up(a)), decode_set(i, @x)})
  def codes(i, a), do: function(i + 1, box(nil_at(i)), vector_step(i, a))
  def vec(i, a, n), do: decode_set(i, app(0, i + 1, codes(i, a), n))

  def formation(i),
    do: every_type(i, statement(i + 1, universe(i), box(nil_at(i)), vector_step(i, @x)))

  def vector_successor(i) do
    goal = eqv(i, vec(i, @one, succ(@x)), {:prod, @one, vec(i, @one, @x)})
    every_type(i, every(0, Higher.carrier(:num), goal))
  end

  def fixed(j, z, s) do
    unless valid?(z, [], j) and valid?(s, [j, 0], j),
      do: raise(ArgumentError, "ill-scoped recursion")

    b = layer(j, z, s)
    g = mu(j, b)
    r = inst(b, g)

    [
      LevelProof.proof(j, r, g, LevelProof.fold(j, b)),
      LevelProof.proof(j, g, r, LevelProof.unroll(j, b))
    ]
  end
end
