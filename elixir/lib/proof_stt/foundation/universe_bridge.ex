defmodule ProofSTT.Foundation.UniverseBridge do
  @moduledoc """
  Import an Omega theorem by translating both endpoints or proving
  membership of the quoted inclusion in a single truth expression.
  Both paths replay the supplied certificate before using its result.
  """
  alias ProofSTT.Foundation.{Omega, OmegaBridge}
  import ProofSTT.Foundation.UniverseProgram, only: [base: 1]
  import ProofSTT.Foundation.UniverseTypes
  import ProofSTT.Foundation.OmegaTypes, only: [mu: 1, select: 2, fiber: 2, encode: 1]
  import ProofSTT.Foundation.Types, only: [up: 1, every: 2, inter: 2, eqv: 2, inc: 2, ex: 1]
  @truth {:lit, nil}
  @x {:var, 0}
  @y {:var, 1}
  @top {:neg, :bot}
  @tags %{join: 5, meet: 6, prod: 7, arr: 8}

  defp hull(s), do: mu({:join, up(s), {:prod, @x, @x}})

  defp ladder do
    above = hull({:prod, @x, power(fiber(@y, @x))})

    mu(
      {:join, {:prod, @truth, region()},
       {:iUnion, numbers(), {:prod, {:prod, @truth, @x}, above}}}
    )
  end

  defp mixed, do: hull({:iUnion, numbers(), fiber(ladder(), @x)})

  defp component(s),
    do: {:iUnion, numbers(), {:prod, @x, {:box, {:meet, fiber(ladder(), @x), up(s)}}}}

  def translate({:var, _} = x), do: {:meet, mixed(), x}
  def translate({:neg, a}), do: {:meet, mixed(), {:neg, translate(a)}}
  def translate({:box, a}), do: component(translate(a))
  def translate({:all, b}), do: {:all, translate(b)}
  def translate({op, a, b}), do: {op, translate(a), translate(b)}
  def translate(t), do: t

  defp fetch(r, e, c), do: fiber(fiber(r, e), c)
  defp tag(k, c), do: {:prod, {:lit, encode(k)}, c}
  defp initial(r), do: every(region(), eqv(fetch(up(r), @truth, tag(2, @x)), :bot))

  # The two interpreters share the syntax of quoted terms. A box in
  # Omega takes components at their ranks. Within a smaller hereditary
  # universe both complement and boxing are restricted to its domain.
  defp basic(r, e, domain, which) do
    u = fn k -> fetch(up(r), up(e), tag(k, @x)) end
    x = fetch(up(r), up(e), @x)
    a = fetch(up(up(r)), up(up(e)), @y)
    b = fetch(up(up(r)), up(up(e)), @x)

    binary = fn op ->
      eqv(fetch(up(up(r)), up(up(e)), tag(@tags[op], {:prod, @y, @x})), {op, a, b})
    end

    box =
      case which do
        :omega -> component(x)
        :internal -> {:meet, up(domain), {:box, x}}
      end

    atoms =
      {:meet, eqv(u.(1), @x),
       {:meet, eqv(u.(3), {:meet, up(domain), {:neg, x}}), eqv(u.(10), box)}}

    pairs =
      {:meet, binary.(:join), {:meet, binary.(:meet), {:meet, binary.(:prod), binary.(:arr)}}}

    {:meet, eqv(fetch(r, e, tag(0, @truth)), :bot),
     {:meet, every(region(), atoms), every(region(), every(region(), pairs))}}
  end

  defp variables(r, e, domain) do
    s = {:prod, @x, up(e)}
    head = eqv(fetch(up(r), s, tag(2, @truth)), read_set(@x))

    tail =
      eqv(
        fetch(up(up(r)), up(s), tag(2, {:prod, @truth, @x})),
        fetch(up(up(r)), up(up(e)), tag(2, @x))
      )

    every(power(domain), {:meet, head, every(region(), tail)})
  end

  defp read_all(r, e, c, domain),
    do: inter(power(domain), fetch(up(r), {:prod, @x, up(e)}, up(c)))

  defp read_union(r, e, a, b, domain),
    do:
      {:iUnion, {:meet, domain, fetch(r, e, a)}, fetch(up(r), {:prod, {:box, @x}, up(e)}, up(b))}

  defp binders(r, e, domain) do
    a =
      eqv(
        fetch(up(r), up(e), tag(4, {:prod, @truth, @x})),
        read_all(up(r), up(e), @x, up(domain))
      )

    r = up(up(r))
    e = up(up(e))

    b =
      eqv(
        fetch(r, e, tag(9, {:prod, @truth, {:prod, @y, @x}})),
        read_union(r, e, @y, @x, up(up(domain)))
      )

    {:meet, every(region(), a), every(region(), every(region(), b))}
  end

  defp equations(r, d, which) do
    body =
      {:meet, basic(up(r), @x, up(d), which),
       {:meet, variables(up(r), @x, up(d)), binders(up(r), @x, up(d))}}

    {:meet, initial(r), every(@top, body)}
  end

  def local_equations(r, d), do: equations(r, d, :internal)
  def interpret(c), do: ex(select(equations(@x, mixed(), :omega), fetch(@x, @truth, up(c))))
  def reflects, do: refine(region(), inc(@truth, interpret(@x)))

  defp raw({:all, b}), do: {:all, 0, raw(b)}
  defp raw({:iUnion, a, b}), do: {:iUnion, 0, raw(a), raw(b)}
  defp raw({op, t}) when op in [:box, :neg], do: {op, raw(t)}
  defp raw({op, a, b}), do: {op, raw(a), raw(b)}
  defp raw(t), do: t

  def code(t), do: OmegaBridge.code(raw(t))
  def direct({x, y, _} = c), do: {[], translate(x), translate(y), [{:lower, {:direct, c}}]}

  def quote_proof({x, y, _} = c),
    do: {[], {:lit, code(inc(x, y))}, reflects(), [{:lower, {:quote, c}}]}

  def runtime({_, {x, y, _}} = c), do: {[], base(x), base(y), [{:lower, {:runtime, c}}]}

  def accepts?({:runtime, {_, {x, y, _}} = c}, a, b),
    do: ProofSTT.Foundation.Checker.valid?(c) and a == base(x) and b == base(y)

  def accepts?({:direct, {x, y, _} = c}, a, b),
    do: Omega.valid?(c) and a == translate(x) and b == translate(y)

  def accepts?({:quote, {x, y, _} = c}, a, b),
    do: Omega.valid?(c) and a == {:lit, code(inc(x, y))} and b == reflects()
end
