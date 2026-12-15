defmodule ProofSTT.Foundation.UniverseStrata do
  @moduledoc """
  Construct expressions and proof obligations for hereditary universes.
  All indices, including variables, are ordinary expressions. The
  hierarchy equations never build a tower from an input integer.
  """

  import ProofSTT.Foundation.Types,
    only: [
      up: 1,
      under: 1,
      inst: 2,
      lift: 1,
      inc: 2,
      eqv: 2,
      ex: 1,
      every: 2,
      every_type: 1,
      typed: 2,
      not_p: 1,
      imp: 2
    ]

  import ProofSTT.Foundation.OmegaTypes, only: [guard: 2, select: 2, collect: 1, fiber: 2]
  import ProofSTT.Foundation.UniverseTypes
  @truth {:lit, nil}
  @top {:neg, :bot}
  @x {:var, 0}
  @y {:var, 1}

  def domain(d), do: collect(named(up(d), @x))

  def stratum(d) do
    v = domain(d)
    pairs = inc({:meet, v, {:prod, @top, @top}}, {:prod, v, v})
    codes = inc({:meet, v, names()}, d)
    {:meet, closed(d), {:meet, pairs, codes}}
  end

  def throughout(p), do: every_type(imp(stratum(@x), p))
  def prior(p), do: every_type(imp({:meet, stratum(@x), named(@y, @x)}, under(p)))

  def law(r) do
    zero = eqv(fiber(r, @truth), inner(0))
    next = eqv(fiber(up(r), {:prod, @truth, @x}), larger(fiber(up(r), @x)))
    {:meet, zero, every(numbers(), next)}
  end

  def tower_at(j), do: ex(select(law(@x), fiber(@x, up(j))))
  def limit, do: least({:iUnion, numbers(), tower_at(@x)})
  def unbounded, do: every(numbers(), small(tower_at(@x)))

  def restrict(d, {:var, _} = x), do: {:meet, d, x}
  def restrict(d, {op, x}) when op in [:neg, :box], do: {:meet, d, {op, restrict(d, x)}}
  def restrict(d, {:all, b}), do: {:all, guard(inc(@x, up(d)), restrict(up(d), b))}
  def restrict(d, {:iUnion, a, b}), do: {:iUnion, restrict(d, a), restrict(up(d), b)}
  def restrict(d, {op, a, b}), do: {op, restrict(d, a), restrict(d, b)}
  def restrict(_, x), do: x
  def model(d, a), do: restrict(domain(d), a)
  def in_model(d, j, b), do: inst(model(up(d), b), j)
  def equivalent(a, b), do: {:meet, imp(a, b), imp(b, a)}

  def schema({:forallIntro, p}, n, g),
    do: {throughout(p), [{n + 1, {[{@truth, stratum(@x)} | lift(g)], @truth, p}}]}

  def schema({:induction, p}, n, g) do
    local = [{@truth, prior(p)}, {@truth, stratum(@x)} | lift(g)]
    {throughout(p), [{n + 1, {local, @truth, p}}]}
  end

  def schema(rule, n, g) do
    {title, ps} = facts(rule)
    {title, Enum.map(ps, &{n, {g, @truth, &1}})}
  end

  defp facts(rule) do
    case rule do
      :outer ->
        {stratum(names()), []}

      :start ->
        {stratum(inner(0)), []}

      {:grow, d} ->
        {stratum(larger(d)), [stratum(d)]}

      {:index, j} ->
        {stratum(tower_at(j)), [typed(j, numbers())]}

      :limit ->
        {stratum(limit()), []}

      {:closed, d} ->
        {closed(d), [stratum(d)]}

      {:self, d} ->
        {not_p(named(d, d)), []}

      {:outside, d} ->
        {not_p(named(d, domain(d))), [closed(d)]}

      {:smaller, d, e} ->
        {equivalent(not_p(inc(e, d)), named(e, d)), [stratum(d), stratum(e)]}

      {:compare, d, e} ->
        {{:join, named(e, d), {:join, eqv(d, e), named(d, e)}}, [stratum(d), stratum(e)]}

      {:gap, d, e} ->
        {{:join, inc(d, e), inc(larger(e), d)}, [stratum(d), stratum(e)]}

      {:embed, d, e} ->
        {inc(d, e), [stratum(d), stratum(e), named(e, d)]}

      {:lift, d, e, a} ->
        {named(e, a), [stratum(d), stratum(e), named(e, d), inc(a, domain(d))]}

      {:size, d} ->
        {equivalent(small(d), not_p(inc(names(), d))), [stratum(d)]}

      :zero ->
        {eqv(tower_at(@truth), inner(0)), []}

      {:stepAt, j} ->
        {eqv(tower_at({:prod, @truth, j}), larger(tower_at(j))), [typed(j, numbers())]}

      {:upper, j} ->
        {inc(tower_at(j), limit()), [typed(j, numbers())]}

      {:least, d} ->
        {inc(limit(), d), [closed(d), every(numbers(), inc(tower_at(@x), up(d)))]}

      {:bound, d, a} ->
        {inc(model(d, a), domain(d)), [closed(d)]}

      {:cut, d, j} ->
        {eqv(in_model(d, j, tower_at(@x)), {:meet, d, tower_at(j)}),
         [stratum(d), typed(j, numbers())]}

      {:room, d, j} ->
        {equivalent(in_model(d, j, small(tower_at(@x))), named(d, tower_at(j))),
         [stratum(d), typed(j, numbers())]}

      {:ceiling, d} ->
        {eqv(model(d, limit()), {:meet, d, limit()}), [stratum(d)]}

      {:full, a} ->
        {eqv(model(names(), a), a), []}

      {:specialize, d, p} ->
        {inst(p, d), [stratum(d), throughout(p)]}
    end
  end
end
