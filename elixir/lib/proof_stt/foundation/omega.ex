defmodule ProofSTT.Foundation.Omega do
  @moduledoc """
  Limit certificate replay. Reuse the common structural and binding
  rules with a depth on every goal. All special rules reconstruct
  expanded terms, including the rank selector and its typing premise.
  """
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Checker, OmegaBridge, OmegaReduction, OmegaTypes}
  import OmegaTypes, except: [valid?: 2]

  import ProofSTT.Foundation.Types,
    only: [up: 1, inst: 2, extend: 2, typed: 2, inc: 2, eqv: 2, imp: 2, not_p: 1]

  @truth {:lit, nil}
  @x {:var, 0}

  def check(text) do
    case Wire.decode_omega(text) do
      {:ok, c} -> if valid?(c), do: :accepted, else: :rejected
      :error -> :invalid
    end
  end

  def valid?({a, b, rs}), do: replay(rs, [{0, {[], a, b}}])

  defp sorted?(n, {g, a, b}) do
    OmegaTypes.valid?(a, n) and OmegaTypes.valid?(b, n) and
      Enum.all?(g, fn {x, y} -> OmegaTypes.valid?(x, n) and OmegaTypes.valid?(y, n) end)
  end

  defp replay([], []), do: true

  defp replay([r | rs], [{n, g} | gs]) do
    sorted?(n, g) and
      case premises(r, n, g) do
        :fail -> false
        ps -> replay(rs, ps ++ gs)
      end
  end

  defp replay(_, _), do: false

  defp ensure(true, ps), do: ps
  defp ensure(false, _), do: :fail
  defp fact(n, g, p), do: {n, {g, @truth, p}}

  @doc false
  def shared({op, _} = r, n, g) when op in [:order, :bind, :derived], do: premises(r, n, g)

  defp premises({:presentation, {:hide, x, y}}, n, {_, @truth, b}),
    do: ensure(b == OmegaReduction.query(x, y), [{n, {[], x, y}}])

  defp premises({:presentation, :restore}, n, {_, a, b}),
    do: [fact(n, [], OmegaReduction.query(a, b))]

  defp premises(:numeral, _, {_, {:lit, v}, b}), do: ensure(numeral?(v) and b == numbers(), [])
  defp premises({:bridge, r}, _, {_, a, b}), do: ensure(OmegaBridge.accepts?(r, a, b), [])
  defp premises({:derived, r}, n, {g, a, b}), do: derived(r, n, g, a, b)

  defp premises({:universe, j, r}, n, {g, @truth, b}) do
    {title, ps} = universe(j, r)
    ensure(b == title, Enum.map([typed(j, numbers()) | ps], &fact(n, g, &1)))
  end

  defp premises({:map, j, r}, n, {g, @truth, b}) do
    {title, ps} = map_rule(n, g, rank_at(j), r)
    ensure(b == title, [fact(n, g, typed(j, numbers())) | ps])
  end

  defp premises({:order, :arr}, n, g), do: common({:call, :arr}, n, g)

  defp premises({:order, {:replace, t, _, _}} = r, n, g),
    do: if(OmegaTypes.valid?(t, n + 1), do: common(r, n, g), else: :fail)

  defp premises({:bind, {op, x}} = r, n, g) when op in [:allL, :exR],
    do: if(OmegaTypes.valid?(x, n), do: common(r, n, g), else: :fail)

  defp premises({op, _} = r, n, g) when op in [:order, :bind], do: common(r, n, g)
  defp premises(_, _, _), do: :fail

  defp common(r, n, g) do
    case {r, Checker.premises(r, g)} do
      {_, :fail} -> :fail
      {{:bind, b}, [p]} when b in [:value, :unionL, :interR, :allR, :exL] -> [{n + 1, p}]
      {{:bind, :unpack}, [p]} -> [{n + 2, p}]
      {{:bind, :unionMono}, [p, q]} -> [{n, p}, {n + 1, q}]
      {{:order, {:split, _, _}}, [p, q]} -> [{n, p}, {n + 1, q}]
      {_, ps} -> Enum.map(ps, &{n, &1})
    end
  end

  defp derived({:internal, x, y}, n, g, @truth, b), do: ensure(b == inc(x, y), [{n, {g, x, y}}])
  defp derived(:external, n, g, a, b), do: [fact(n, g, inc(a, b))]

  defp derived({:assume, x, y, p}, n, g, @truth, b),
    do: ensure(b == imp(inc(x, y), p), [fact(n, [{x, y} | g], p)])

  defp derived({:contradiction, x}, n, g, _, _), do: [fact(n, g, x), fact(n, g, not_p(x))]

  defp derived({:positive, t}, _, _, @truth, b),
    do: ensure(b == increasing(t) and positive?(t), [])

  defp derived({:fixed, t}, n, g, @truth, b),
    do: ensure(b == eqv(mu(t), inst(t, mu(t))), [fact(n, g, increasing(t))])

  defp derived({:induct, t}, n, g, a, b),
    do: ensure(a == mu(t), [fact(n, g, increasing(t)), {n, {g, inst(t, {:meet, a, b}), b}}])

  defp derived(:box, n, g, {:box, x}, {:box, y}), do: [{n, {g, x, y}}, {n, {g, y, x}}]

  defp derived(:unbox, n, g, a, b),
    do: [{n, {g, a, homogeneous()}}, {n, {g, {:box, a}, {:box, b}}}]

  defp derived(_, _, _, _, _), do: :fail

  @doc "Expanded universe claim and its additional premises."
  def universe(j, r) do
    d = rank_at(j)

    case r do
      :successor -> {typed(successor(j), numbers()), []}
      :stepUp -> {eqv(rank_at(successor(j)), next(d)), []}
      :region -> {inc(d, homogeneous()), []}
      :codes -> {typed(box_in(next(d), universe_at(d)), universe_at(rank_at(successor(j)))), []}
      {:boxed, x} -> {typed(box_in(d, x), universe_at(d)), []}
      {:openBox, x} -> {eqv(decode(box_in(d, x)), {:meet, d, x}), []}
      {:closeBox, x} -> {eqv(box_in(d, decode(x)), x), [typed(x, universe_at(d))]}
      {:lower, x} -> {eqv(decode(promote(d, x)), {:meet, d, x}), []}
      :distinct -> {inc(universe_at(d), {:neg, universe_at(rank_at(successor(j)))}), []}
      {:boundedSigma, a, b} -> {inc(sigma(d, a, b), d), []}
      {:boundedPi, a, b} -> {inc(pi_space(d, a, b), rank_at(successor(j))), []}
    end
  end

  defp map_rule(n, g, d, {:intro, a, b, t}) do
    {typed(lambda(d, a, t), pi_space(d, a, b)),
     [
       fact(n + 1, extend(g, {:meet, d, a}), typed(t, {:meet, up(d), b}))
     ]}
  end

  defp map_rule(n, g, d, {:apply, a, b, f, x}) do
    {typed(app(f, x), {:meet, d, inst(b, x)}),
     [
       fact(n, g, typed(f, pi_space(d, a, b))),
       fact(n, g, typed(x, {:meet, d, a}))
     ]}
  end

  defp map_rule(n, g, d, {:beta, a, t, x}) do
    {eqv(app(lambda(d, a, t), x), {:meet, d, inst(t, x)}), [fact(n, g, typed(x, {:meet, d, a}))]}
  end

  defp map_rule(n, g, d, {:eta, a, b, f}) do
    {eqv(lambda(d, a, app(up(f), @x)), f), [fact(n, g, typed(f, pi_space(d, a, b)))]}
  end

  defp map_rule(n, g, d, {:ext, a, b, f, h}) do
    {eqv(f, h),
     [
       fact(n, g, typed(f, pi_space(d, a, b))),
       fact(n, g, typed(h, pi_space(d, a, b))),
       fact(n + 1, extend(g, {:meet, d, a}), eqv(app(up(f), @x), app(up(h), @x)))
     ]}
  end
end
