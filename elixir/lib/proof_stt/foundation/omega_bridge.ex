defmodule ProofSTT.Foundation.OmegaBridge do
  @moduledoc """
  Two explicit imports of lower-rank inclusions. The quoted form uses
  one closed algebra expression for the truth condition at all finite
  levels. Both imports check the lower certificate from scratch.
  """
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Levels, Ranked}
  import ProofSTT.Foundation.OmegaTypes
  import ProofSTT.Foundation.Types, only: [up: 1, every: 2, eqv: 2, inc: 2, ex: 1]

  @x {:var, 0}
  @y {:var, 1}
  @truth {:lit, nil}
  @top {:neg, :bot}
  @tags %{join: 5, meet: 6, prod: 7, arr: 8}
  @unary %{neg: 3, box: 10}

  def at_rank(i, t), do: {:meet, region(i), translate(t)}
  defp translate({:all, j, b}), do: for_sets(region(j), translate(b))
  defp translate({:iUnion, j, a, b}), do: for_values(region(j), translate(a), translate(b))
  defp translate({op, t}) when is_map_key(@unary, op), do: {op, translate(t)}
  defp translate({op, a, b}) when is_map_key(@tags, op), do: {op, translate(a), translate(b)}
  defp translate(t), do: t

  defp fits?(i, t, a) do
    n = depth(a)
    i <= n and bounded?(t, n)
  end

  defp bounded?({:all, j, b}, n), do: j <= n and bounded?(b, n)
  defp bounded?({:iUnion, j, a, b}, n), do: j <= n and bounded?(a, n) and bounded?(b, n)
  defp bounded?({op, t}, n) when is_map_key(@unary, op), do: bounded?(t, n)
  defp bounded?({op, a, b}, n) when is_map_key(@tags, op), do: bounded?(a, n) and bounded?(b, n)
  defp bounded?(_, _), do: true

  # Compare unary labels by consuming the submitted value. Never expand
  # an untrusted natural-number rank to check whether the quote matches.
  defp label?(nil, 0), do: true
  defp label?({:cons, nil, x}, i) when i > 0, do: label?(x, i - 1)
  defp label?(_, _), do: false

  defp quoted?({:cons, nil, nil}, :bot), do: true
  defp quoted?({:cons, k, v}, {:lit, v}), do: label?(k, 1)
  defp quoted?({:cons, k, v}, {:var, i}), do: label?(k, 2) and label?(v, i)

  defp quoted?({:cons, k, v}, {op, t}) when is_map_key(@unary, op),
    do: label?(k, @unary[op]) and quoted?(v, t)

  defp quoted?({:cons, k, {:cons, j, c}}, {:all, i, t}),
    do: label?(k, 4) and label?(j, i) and quoted?(c, t)

  defp quoted?({:cons, k, {:cons, c, d}}, {op, a, b}) when is_map_key(@tags, op),
    do: label?(k, @tags[op]) and quoted?(c, a) and quoted?(d, b)

  defp quoted?({:cons, k, {:cons, j, {:cons, c, d}}}, {:iUnion, i, a, b}),
    do: label?(k, 9) and label?(j, i) and quoted?(c, a) and quoted?(d, b)

  defp quoted?(_, _), do: false

  defp extend(d, t, e), do: {:prod, box_in(d, t), e}
  defp fetch(r, e, c), do: fiber(fiber(r, e), c)
  defp tagged(k, c), do: {:prod, {:lit, encode(k)}, c}
  defp initial(r), do: every(region(0), eqv(fetch(up(r), @truth, tagged(2, @x)), :bot))

  defp basic(r, e) do
    u = fn k -> fetch(up(r), up(e), tagged(k, @x)) end
    x = fetch(up(r), up(e), @x)
    a = fetch(up(up(r)), up(up(e)), @y)
    b = fetch(up(up(r)), up(up(e)), @x)

    binary = fn op ->
      eqv(fetch(up(up(r)), up(up(e)), tagged(@tags[op], {:prod, @y, @x})), {op, a, b})
    end

    atoms = {:meet, eqv(u.(1), @x), {:meet, eqv(u.(3), {:neg, x}), eqv(u.(10), {:box, x})}}

    pairs =
      {:meet, binary.(:join), {:meet, binary.(:meet), {:meet, binary.(:prod), binary.(:arr)}}}

    {:meet, eqv(fetch(r, e, tagged(0, @truth)), :bot),
     {:meet, every(region(0), atoms), every(region(0), every(region(0), pairs))}}
  end

  defp variables(r, e, j) do
    s = extend(rank_at(up(j)), @x, up(e))
    head = eqv(fetch(up(r), s, tagged(2, @truth)), @x)

    tail =
      eqv(
        fetch(up(up(r)), up(s), tagged(2, {:prod, @truth, @x})),
        fetch(up(up(r)), up(up(e)), tagged(2, @x))
      )

    for_sets(rank_at(j), {:meet, head, every(region(0), tail)})
  end

  defp child(r, e, j, c), do: fetch(up(r), extend(rank_at(up(j)), @x, up(e)), up(c))

  defp binders(r, e, j) do
    all =
      eqv(
        fetch(up(r), up(e), tagged(4, {:prod, up(j), @x})),
        for_sets(rank_at(up(j)), child(up(r), up(e), up(j), @x))
      )

    r = up(up(r))
    e = up(up(e))
    j = up(up(j))

    union =
      eqv(
        fetch(r, e, tagged(9, {:prod, j, {:prod, @y, @x}})),
        for_values(rank_at(j), fetch(r, e, @y), child(r, e, j, @x))
      )

    {:meet, every(region(0), all), every(region(0), every(region(0), union))}
  end

  defp equations(r) do
    indexed = {:meet, variables(up(up(r)), @y, @x), binders(up(up(r)), @y, @x)}
    {:meet, initial(r), every(@top, {:meet, basic(up(r), @x), every(numbers(), indexed)})}
  end

  def interpret(c), do: ex(select(equations(@x), fetch(@x, @truth, up(c))))
  def reflects, do: {:iUnion, region(0), select(inc(@truth, interpret(@x)), @x)}

  def accepts?({kind, p}, a, b) do
    case Wire.expand_levels(p) do
      {:ok, c} -> matches?(kind, a, b, c) and Levels.valid?(c)
      :error -> false
    end
  end

  defp matches?(:direct, a, b, {i, x, y, _}),
    do: fits?(i, x, a) and fits?(i, y, b) and a == at_rank(i, x) and b == at_rank(i, y)

  defp matches?(:quote, {:lit, v}, b, {i, x, y, _}),
    do: quoted?(v, Ranked.inc(i, x, y)) and b == reflects()

  defp matches?(_, _, _, _), do: false

  def direct({i, x, y, _} = c),
    do: {at_rank(i, x), at_rank(i, y), [{:bridge, {:direct, Wire.pack_levels(c)}}]}

  def quote_proof({i, x, y, _} = c) do
    {{:lit, code(Ranked.inc(i, x, y))}, reflects(), [{:bridge, {:quote, Wire.pack_levels(c)}}]}
  end

  def code(:bot), do: {:cons, nil, nil}
  def code({:lit, v}), do: {:cons, encode(1), v}
  def code({:var, i}), do: {:cons, encode(2), encode(i)}
  def code({op, t}) when is_map_key(@unary, op), do: {:cons, encode(@unary[op]), code(t)}
  def code({:all, j, b}), do: {:cons, encode(4), {:cons, encode(j), code(b)}}

  def code({op, a, b}) when is_map_key(@tags, op),
    do: {:cons, encode(@tags[op]), {:cons, code(a), code(b)}}

  def code({:iUnion, j, a, b}),
    do: {:cons, encode(9), {:cons, encode(j), {:cons, code(a), code(b)}}}
end
