defmodule ProofSTT.Foundation.Quotients do
  @moduledoc """
  Generate a class using every invariant subset of the carrier.
  Agreement is checked in the context of a generating pair.
  """
  import ProofSTT.Foundation.Types,
    only: [up: 1, under: 1, every: 2, eqv: 2, typed: 2, imp: 2, inc: 2, inst: 2, extend: 2]

  import ProofSTT.Foundation.OmegaTypes, only: [guard: 2]
  import ProofSTT.Foundation.UniverseTypes, only: [small: 1, named: 2, closed: 1, read_set: 1]

  @x {:var, 0}
  @y {:var, 1}
  @truth {:lit, nil}
  @edge {:prod, @y, @x}

  def invariant(a, r, s),
    do: eqv({:meet, r, {:prod, {:meet, a, s}, a}}, {:meet, r, {:prod, a, {:meet, a, s}}})

  def rep(a, r, x) do
    test = {:meet, invariant(up(a), up(r), @x), inc(up(x), @x)}
    {:box, {:meet, a, {:all, guard(test, @x)}}}
  end

  def quotient(a, r), do: {:iUnion, a, rep(up(a), up(r), @x)}
  def descend(q, t), do: {:iUnion, read_set(q), t}

  def respects(a, r, t),
    do: every(a, every(up(a), imp(inc(@edge, up(up(r))), eqv(up(t), under(t)))))

  def at_rep(a, r, b), do: inst(under(b), rep(up(a), up(r), @x))

  defp fact(n, g, t), do: {n, {g, @truth, t}}
  defp branch(n, g, a, t), do: fact(n + 1, extend(g, a), t)

  def schema({:form, d, a, r}, n, g),
    do: {named(d, quotient(a, r)), [fact(n, g, closed(d)), fact(n, g, named(d, a))]}

  def schema({:intro, a, r, x}, n, g),
    do: {typed(rep(a, r, x), quotient(a, r)), [fact(n, g, small(a)), fact(n, g, typed(x, a))]}

  def schema({:identify, a, r, x, y}, n, g),
    do:
      {eqv(rep(a, r, x), rep(a, r, y)),
       [fact(n, g, typed(x, a)), fact(n, g, typed(y, a)), {n, {g, {:prod, x, y}, r}}]}

  def schema({:induct, a, r, p}, n, g),
    do: {every(quotient(a, r), p), [branch(n, g, a, at_rep(a, r, p))]}

  def schema({:respect, a, r, t}, n, g) do
    ctx = [{@edge, up(up(r))} | extend(extend(g, a), up(a))]
    {respects(a, r, t), [fact(n + 2, ctx, eqv(up(t), under(t)))]}
  end

  def schema({:elim, a, r, b, t, q}, n, g),
    do:
      {typed(descend(q, t), inst(b, q)),
       [
         fact(n, g, respects(a, r, t)),
         fact(n, g, typed(q, quotient(a, r))),
         branch(n, g, a, typed(t, at_rep(a, r, b)))
       ]}

  def schema({:beta, a, r, t, x}, n, g),
    do:
      {eqv(descend(rep(a, r, x), t), inst(t, x)),
       [fact(n, g, small(a)), fact(n, g, respects(a, r, t)), fact(n, g, typed(x, a))]}
end
