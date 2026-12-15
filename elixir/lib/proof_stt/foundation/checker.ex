defmodule ProofSTT.Foundation.Checker do
  @moduledoc """
  Independent checker for finite, closed proofs over executable closures.
  Native proofs and the optional earlier lemmas are replayed from scratch.
  """
  alias ProofSTT.{Machine, Wire}
  alias ProofSTT.Checker, as: Legacy
  alias ProofSTT.Foundation.{Cycle, Plan, Safety, Visibility}
  import ProofSTT.Foundation.Types
  @truth {:lit, nil}
  @x {:var, 0}

  def check(text, legacy \\ false) do
    case decode(text, legacy) do
      {:ok, bundle} -> if valid?(bundle), do: :accepted, else: :rejected
      :error -> :invalid
    end
  end

  @doc "Decode a runtime bundle or translate a previous certificate for replay."
  def decode(text, false), do: Wire.decode_foundation(text)

  def decode(text, true) do
    with {:ok, {x, y, _} = c} <- Wire.decode(text) do
      {:ok, {[c], {embed(x), embed(y), [{:order, {:hyp, 0}}]}}}
    end
  end

  def valid?({cs, {a, b, steps}}) do
    scoped?(a, 0) and scoped?(b, 0) and Enum.all?(cs, &Legacy.valid?/1) and
      replay(steps, [{Enum.map(cs, fn {x, y, _} -> {embed(x), embed(y)} end), a, b}])
  end

  defp replay([], []), do: true

  defp replay([r | rs], [g | gs]) do
    case premises(r, g) do
      :fail -> false
      ps -> replay(rs, ps ++ gs)
    end
  end

  defp replay(_, _), do: false

  defp ensure(ok, goals \\ []), do: if(ok, do: goals, else: :fail)

  @doc false
  def premises({:order, r}, g), do: order(r, g)
  def premises({:bind, b}, g), do: binder(b, g)
  def premises({:call, c}, g), do: call(c, g)

  # The identical Boolean and structural rules work on opaque leaves.
  # Substitution, singletons and all binders use the revised syntax.
  defp order(r, g)
       when r in [:refl, :left, :right, :both, :inl, :inr, :casesOf, :neg, :exclude, :prod],
       do: Legacy.premises(r, g)

  defp order({op, _} = r, g) when op in [:hyp, :trans, :bool, :prodApart],
    do: Legacy.premises(r, g)

  defp order({:cut, _, _} = r, g), do: Legacy.premises(r, g)
  defp order(:top, {_, _, {:neg, :bot}}), do: []
  defp order(:bot, {_, :bot, _}), do: []

  defp order({:split, x, y}, {g, a, b}),
    do: [{[{x, y} | g], a, b}, {extend(g, diff(x, y)), up(a), up(b)}]

  defp order({:schema, x, y, args}, {_, a, b}),
    do: ensure(a == bind(x, args) and b == bind(y, args), [{[], x, y}])

  defp order(:disjoint, {g, a, {:neg, y}}), do: [{g, y, {:neg, a}}]

  defp order(:pairL, {g, {:lit, {:cons, x, y}}, b}),
    do: [{g, {:prod, {:lit, x}, {:lit, y}}, b}]

  defp order(:pairR, {g, a, {:lit, {:cons, x, y}}}),
    do: [{g, a, {:prod, {:lit, x}, {:lit, y}}}]

  defp order(:apart, {_, {:lit, x}, {:neg, {:lit, y}}}), do: ensure(x != y)

  defp order(:apart, {_, {:lit, x}, {:neg, {:prod, _, _}}}),
    do: ensure(not match?({:cons, _, _}, x))

  defp order({:literal, v}, {_, @truth, b}), do: ensure(b == single({:lit, v}))

  defp order({:paired, x, y}, {g, @truth, b}),
    do: ensure(b == single({:prod, x, y}), [{g, @truth, single(x)}, {g, @truth, single(y)}])

  defp order(:unique, {g, a, b}), do: [{g, @truth, single(a)}, {g, @truth, single(b)}, {g, b, a}]
  defp order({:empty, x}, {g, _, _}), do: [{g, @truth, single(x)}, {g, x, :bot}]

  defp order({:replace, t, x, y}, {g, a, b}),
    do: ensure(a == inst(t, x) and b == inst(t, y), [{g, x, y}, {g, y, x}])

  defp order(_, _), do: :fail

  defp binder(:value, {g, a, b}), do: [{extend(g, a), @x, up(b)}]

  defp binder(:unpack, {g, {:prod, x, y}, b}),
    do: [{extend(extend(g, x), up(y)), {:prod, {:var, 1}, @x}, up(up(b))}]

  defp binder(:unionL, {g, {:iUnion, c, d}, b}), do: [{extend(g, c), d, up(b)}]

  defp binder({:unionR, x}, {g, a, {:iUnion, c, d}}),
    do: [{g, @truth, single(x)}, {g, x, c}, {g, a, inst(d, x)}]

  defp binder(:unionMono, {g, {:iUnion, x, y}, {:iUnion, u, v}}),
    do: [{g, x, u}, {extend(g, x), y, v}]

  defp binder({:interL, x}, {g, {:neg, {:iUnion, c, {:neg, d}}}, b}),
    do: [{g, @truth, single(x)}, {g, x, c}, {g, inst(d, x), b}]

  defp binder(:interR, {g, a, {:neg, {:iUnion, c, {:neg, d}}}}),
    do: [{extend(g, c), up(a), d}]

  defp binder({:allL, x}, {g, {:all, d}, b}), do: [{g, inst(d, x), b}]
  defp binder(:allR, {g, a, {:all, d}}), do: [{lift(g), up(a), d}]
  defp binder(:exL, {g, {:neg, {:all, {:neg, d}}}, b}), do: [{lift(g), d, up(b)}]
  defp binder({:exR, x}, {g, a, {:neg, {:all, {:neg, d}}}}), do: [{g, a, inst(d, x)}]
  defp binder(_, _), do: :fail

  defp call(r, g) when r in [:arr, :partition, :overlap], do: Legacy.premises(r, g)
  defp call(:kind, {_, {:arr, _, _}, {:arr, :bot, :bot}}), do: []

  defp call(:each, {g, a, {:arr, x, y}}),
    do: [{g, a, funs()}, {extend(g, x), up(a), {:arr, @x, up(y)}}]

  defp call(:distribute, {g, {:arr, x, {:join, y, z}}, b}),
    do: [{g, @truth, single(x)}, {g, {:join, {:arr, x, y}, {:arr, x, z}}, b}]

  defp call({:result, f, x, y}, {g, @truth, b}),
    do:
      ensure(b == typed(image(f, x), y), [
        {g, @truth, single(f)},
        {g, @truth, single(x)},
        {g, f, total(x, y)}
      ])

  defp call(:expose, {g, a, b}),
    do: ensure(b == Visibility.compile(a), [{g, a, Visibility.input({:neg, truth()})}])

  defp call(:restore, {_, a, b}), do: ensure(a == Visibility.compile(b), [])

  defp call(:context, {g, {:arr, y, :bot}, {:arr, x, :bot}}),
    do: [{g, @truth, single(x)}, {g, @truth, single(y)}, {g, {:prod, x, y}, simulation()}]

  defp call(:context, {g, {:prod, x, y}, b}),
    do:
      ensure(b == simulation(), [
        {g, @truth, single(x)},
        {g, @truth, single(y)},
        {g, {:arr, y, :bot}, {:arr, x, :bot}}
      ])

  defp call(:identity, {g, {:lit, {:closure, {:var, 0}, _}}, {:arr, x, y}}), do: [{g, x, y}]

  defp call({:observe, n, f, x, r}, {_, @truth, b}) do
    claim =
      case r do
        :error -> fails_at({:lit, f}, {:lit, x})
        {:ok, y} -> returns({:lit, f}, {:lit, x}, {:lit, y})
      end

    ensure(b == claim and Machine.run(n, {:call, f, x}) == r)
  end

  defp call({:cycle, n, start, period, f, x}, {_, @truth, b}) do
    ensure(
      b == diverges_at({:lit, f}, {:lit, x}) and Cycle.valid?({:call, f, x}, n, start, period)
    )
  end

  defp call({:program, x, p}, {g, {:lit, {:closure, e, s}}, b}) do
    if e == Plan.erase(p) do
      {y, gs} = Plan.infer(p, extend(g, x), [@x | Enum.map(s, &{:lit, &1})])
      [{g, pi(x, y), b} | gs]
    else
      :fail
    end
  end

  defp call({:safety, p}, {g, {:lit, {:closure, e, s}}, {:arr, x, y}}) do
    if e == Safety.erase(p), do: Safety.goals(p, g, x, y, s), else: :fail
  end

  defp call(_, _), do: :fail
end
