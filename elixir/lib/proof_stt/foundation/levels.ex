defmodule ProofSTT.Foundation.Levels do
  @moduledoc """
  Replay certificates for stratified types. A goal consists of the stack of
  levels, local assumptions, output level and the two terms being compared.
  The input is decoded against a closed schema before replay.
  """
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Calculation, Checker, Ranked}
  import Ranked, except: [valid?: 3]
  @truth {:lit, nil}
  @x {:var, 0}

  def check(text) do
    case Wire.decode_levels(text) do
      {:ok, c} -> if valid?(c), do: :accepted, else: :rejected
      :error -> :invalid
    end
  end

  def valid?({i, a, b, steps}), do: replay(steps, [{[], [], i, a, b}])

  defp sorted?({s, g, i, a, b}) do
    Ranked.valid?(a, s, i) and Ranked.valid?(b, s, i) and
      Enum.all?(g, fn {j, x, y} -> Ranked.valid?(x, s, j) and Ranked.valid?(y, s, j) end)
  end

  defp replay([], []), do: true

  defp replay([r | rs], [g | gs]) do
    sorted?(g) and
      case premises(r, g) do
        :fail -> false
        ps -> replay(rs, ps ++ gs)
      end
  end

  defp replay(_, _), do: false

  defp ensure(true, goals), do: goals
  defp ensure(false, _), do: :fail

  @doc false
  def premises({:order, r}, g), do: order(r, g)
  def premises({:bind, r}, g), do: binder(r, g)
  def premises({:calculate, r}, g), do: Calculation.premises(r, g)
  def premises({:bridge, r}, g), do: bridge(r, g)

  def premises({:map, i, j, r}, {_, _, _, _, b} = g) do
    if abs(i - j) <= height(b), do: map_step(i, j, r, g), else: :fail
  end

  def premises({:pair, i, j, r}, {s, g, 0, @truth, b}) do
    if abs(i - j) <= height(b), do: pair_step(i, j, r, s, g, b), else: :fail
  end

  def premises({:pair, _, _, _}, _), do: :fail

  defp pair_step(i, j, {:intro, a, t, x, y}, s, g, b) do
    ensure(
      Ranked.valid?(t, [i | s], j) and
        b == typed(max(i, j), pack(i, j, x, y), mixed_sum(i, j, a, t)),
      [{s, g, 0, @truth, typed(i, x, a)}, {s, g, 0, @truth, typed(j, y, inst(t, x))}]
    )
  end

  defp pair_step(i, j, {:elim, a, t, p}, s, g, b) do
    x = first(i, j, p)
    y = second(i, j, p)

    ensure(
      Ranked.valid?(t, [i | s], j) and b == {:meet, typed(i, x, a), typed(j, y, inst(t, x))},
      [{s, g, 0, @truth, typed(max(i, j), p, mixed_sum(i, j, a, t))}]
    )
  end

  defp pair_step(i, j, {:beta, x, y}, s, g, b) do
    p = pack(i, j, x, y)

    ensure(
      b == {:meet, eqv(i, first(i, j, p), x), eqv(j, second(i, j, p), y)},
      [{s, g, 0, @truth, single(i, x)}, {s, g, 0, @truth, single(j, y)}]
    )
  end

  defp pair_step(i, j, {:eta, a, t, p}, s, g, b) do
    k = max(i, j)

    ensure(
      b == eqv(k, pack(i, j, first(i, j, p), second(i, j, p)), p),
      [{s, g, 0, @truth, typed(k, p, mixed_sum(i, j, a, t))}]
    )
  end

  defp map_step(i, j, {:intro, d, p, t}, {s, g, k, a, b}) do
    ctx = extend(g, i, d)

    ensure(
      k == max(i, j) + 1 and a == lambda(i, j, d, t) and b == mixed_pi(i, j, d, p),
      [{[i | s], ctx, 0, @truth, single(j, t)}, {[i | s], ctx, j, t, p}]
    )
  end

  defp map_step(i, j, {:apply, d, p, f, x}, {s, g, 0, @truth, b}),
    do:
      ensure(
        Ranked.valid?(p, [i | s], j) and b == typed(j, app(i, j, f, x), inst(p, x)),
        [
          {s, g, 0, @truth, typed(max(i, j) + 1, f, mixed_pi(i, j, d, p))},
          {s, g, 0, @truth, typed(i, x, d)}
        ]
      )

  defp map_step(i, j, {:beta, d, t, x}, {s, g, 0, @truth, b}),
    do:
      ensure(
        Ranked.valid?(t, [i | s], j) and b == eqv(j, app(i, j, lambda(i, j, d, t), x), inst(t, x)),
        [{s, g, 0, @truth, typed(i, x, d)}]
      )

  defp map_step(i, j, {:eta, d, p, f}, {s, g, 0, @truth, b}) do
    k = max(i, j) + 1

    ensure(
      b == eqv(k, lambda(i, j, d, app(i, j, up(f), @x)), f),
      [{s, g, 0, @truth, typed(k, f, mixed_pi(i, j, d, p))}]
    )
  end

  defp map_step(_, _, _, _), do: :fail

  defp order(:refl, {_, _, _, a, a}), do: []
  defp order(:top, {_, _, _, _, {:neg, :bot}}), do: []
  defp order(:bot, {_, _, _, :bot, _}), do: []
  defp order({:hyp, n}, {_, g, i, a, b}), do: ensure(Enum.at(g, n) == {i, a, b}, [])
  defp order({:trans, x}, {s, g, i, a, b}), do: [{s, g, i, a, x}, {s, g, i, x, b}]

  defp order({:cut, j, x, y}, {s, g, i, a, b}),
    do: [{s, g, j, x, y}, {s, [{j, x, y} | g], i, a, b}]

  defp order({:split, j, x, y}, {s, g, i, a, b}),
    do: [{s, [{j, x, y} | g], i, a, b}, {[j | s], extend(g, j, diff(x, y)), i, up(a), up(b)}]

  defp order(:left, {s, g, i, {:meet, x, _}, b}), do: [{s, g, i, x, b}]
  defp order(:right, {s, g, i, {:meet, _, y}, b}), do: [{s, g, i, y, b}]
  defp order(:both, {s, g, i, a, {:meet, x, y}}), do: [{s, g, i, a, x}, {s, g, i, a, y}]
  defp order(:inl, {s, g, i, a, {:join, x, _}}), do: [{s, g, i, a, x}]
  defp order(:inr, {s, g, i, a, {:join, _, y}}), do: [{s, g, i, a, y}]
  defp order(:casesOf, {s, g, i, {:join, x, y}, b}), do: [{s, g, i, x, b}, {s, g, i, y, b}]
  defp order(:neg, {s, g, i, {:neg, x}, {:neg, y}}), do: [{s, g, i, y, x}]
  defp order(:contra, {s, g, i, {:meet, x, {:neg, y}}, :bot}), do: [{s, g, i, x, y}]
  defp order(:disjoint, {s, g, i, a, {:neg, y}}), do: [{s, g, i, y, {:neg, a}}]

  defp order({:byCases, x}, {s, g, i, a, b}),
    do: [{s, g, i, {:meet, a, x}, b}, {s, g, i, diff(a, x), b}]

  defp order(:prod, {s, g, i, {:prod, x, y}, {:prod, u, v}}),
    do: [{s, g, i, x, u}, {s, g, i, y, v}]

  defp order(:arr, {s, g, 0, {:arr, x, y}, {:arr, u, v}}),
    do: [{s, g, 0, u, x}, {s, g, 0, y, v}]

  defp order(:unique, {s, g, i, a, b}),
    do: [{s, g, 0, @truth, single(i, a)}, {s, g, 0, @truth, single(i, b)}, {s, g, i, b, a}]

  defp order({:empty, j, x}, {s, g, _, _, _}),
    do: [{s, g, 0, @truth, single(j, x)}, {s, g, j, x, :bot}]

  defp order({:replace, j, t, x, y}, {s, g, i, a, b}),
    do:
      ensure(
        Ranked.valid?(t, [j | s], i) and a == inst(t, x) and b == inst(t, y),
        [{s, g, j, x, y}, {s, g, j, y, x}]
      )

  defp order(_, _), do: :fail

  defp binder(:value, {s, g, i, a, b}), do: [{[i | s], extend(g, i, a), i, @x, up(b)}]

  defp binder(:unionL, {s, g, i, {:iUnion, j, c, d}, b}),
    do: [{[j | s], extend(g, j, c), i, d, up(b)}]

  defp binder({:unionR, x}, {s, g, i, a, {:iUnion, j, c, d}}),
    do: [{s, g, 0, @truth, single(j, x)}, {s, g, j, x, c}, {s, g, i, a, inst(d, x)}]

  defp binder(:unionMono, {s, g, i, {:iUnion, j, x, y}, {:iUnion, j, u, v}}),
    do: [{s, g, j, x, u}, {[j | s], extend(g, j, x), i, y, v}]

  defp binder({:interL, x}, {s, g, i, {:neg, {:iUnion, j, c, {:neg, d}}}, b}),
    do: [{s, g, 0, @truth, single(j, x)}, {s, g, j, x, c}, {s, g, i, inst(d, x), b}]

  defp binder(:interR, {s, g, i, a, {:neg, {:iUnion, j, c, {:neg, d}}}}),
    do: [{[j | s], extend(g, j, c), i, up(a), d}]

  defp binder({:allL, x}, {s, g, i, {:all, j, d}, b}),
    do: ensure(Ranked.valid?(x, s, j), [{s, g, i, inst(d, x), b}])

  defp binder(:allR, {s, g, i, a, {:all, j, d}}), do: [{[j | s], lift(g), i, up(a), d}]

  defp binder(:exL, {s, g, i, {:neg, {:all, j, {:neg, d}}}, b}),
    do: [{[j | s], lift(g), i, d, up(b)}]

  defp binder({:exR, x}, {s, g, i, a, {:neg, {:all, j, {:neg, d}}}}),
    do: ensure(Ranked.valid?(x, s, j), [{s, g, i, a, inst(d, x)}])

  defp binder(_, _), do: :fail

  defp bridge({:literal, x}, {_, _, 0, @truth, b}), do: ensure(b == single(0, {:lit, x}), [])
  defp bridge({:boxed, j, x}, {_, _, 0, @truth, b}), do: ensure(b == single(j + 1, box(x)), [])

  defp bridge({:paired, j, x, y}, {s, g, 0, @truth, b}),
    do:
      ensure(
        b == single(j, {:prod, x, y}),
        [{s, g, 0, @truth, single(j, x)}, {s, g, 0, @truth, single(j, y)}]
      )

  defp bridge(:box, {s, g, i, {:box, a}, {:box, b}}) when i > 0,
    do: [{s, g, i - 1, a, b}, {s, g, i - 1, b, a}]

  defp bridge(:unbox, {s, g, i, a, b}), do: [{s, g, i + 1, box(a), box(b)}]

  defp bridge({:graph, f, x, y}, {s, g, 1, a, b}),
    do:
      ensure(
        a == as_map(f, x) and b == space(0, x, y),
        [{s, g, 0, @truth, single(0, f)}, {s, g, 0, f, total(x, y)}]
      )

  defp bridge({:base, {_, {x, y, _}} = c}, {_, _, 0, a, b}),
    do: ensure(a == base(x) and b == base(y) and Checker.valid?(c), [])

  defp bridge(_, _), do: :fail
end
