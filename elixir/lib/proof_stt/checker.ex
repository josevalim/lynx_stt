defmodule ProofSTT.Checker do
  @moduledoc """
  Independent replay of ProofSTT.Algebra.Kernel certificates. The public
  entry point checks the entire wire schema before looking at any rule.
  """
  alias ProofSTT.{Annotation, Dependent, Machine, Symbolic, Wire}
  import ProofSTT.Algebra

  def check(text) when is_binary(text) do
    case Wire.decode(text) do
      {:ok, c} ->
        if valid?(c) do
          :accepted
        else
          :rejected
        end

      :error ->
        :invalid
    end
  end

  @doc false
  def valid?({a, b, rs}), do: scoped?(a, 0) and scoped?(b, 0) and replay(rs, [{[], a, b}])

  @doc false
  def premises(rule, goal), do: step(rule, goal)

  defp replay([], []), do: true

  defp replay([r | rs], [g | gs]) do
    case step(r, g) do
      :fail -> false
      next -> replay(rs, next ++ gs)
    end
  end

  defp replay(_, _), do: false

  defp lift(ctx), do: Enum.map(ctx, fn {a, b} -> {up(a), up(b)} end)
  defp ensure(ok, goals \\ []), do: if(ok, do: goals, else: :fail)

  defp inputs(g, is), do: Enum.map(Enum.uniq(is), fn i -> {g, top(), single({:var, i})} end)

  defp step(:refl, {_, a, a}), do: []
  defp step(:conv, {_, a, b}), do: ensure(nf(a) == nf(b))

  defp step({:schema, x, y, args}, {_, a, b}) do
    ensure(a == bind(x, args) and b == bind(y, args), [{[], x, y}])
  end

  defp step(:apart, {_, a, {:neg, t}}), do: ensure(apart?(a, t))

  defp step({:prodApart, first}, {g, {:prod, x, y}, {:neg, {:prod, u, v}}}) do
    if first, do: [{g, x, {:neg, u}}], else: [{g, y, {:neg, v}}]
  end

  defp step(:overlap, {g, {:meet, {:arr, x, y}, {:arr, u, v}}, b}),
    do: [{g, {:arr, {:meet, x, u}, {:meet, y, v}}, b}]

  defp step(:partition, {g, a, {:arr, {:join, x, y}, z}}),
    do: [{g, a, {:arr, x, z}}, {g, a, {:arr, y, z}}]

  defp step({:hyp, i}, {g, a, b}), do: ensure(Enum.fetch(g, i) == {:ok, {a, b}})

  defp step({:bool, n}, {g, a, b}) do
    hs = Enum.map(g, fn {c, d} -> {true, imp(c, d)} end)
    ensure(refute(n, [{[{true, a}, {false, b} | hs], []}]))
  end

  defp step({:cut, c, d}, {g, a, b}), do: [{g, c, d}, {[{c, d} | g], a, b}]
  defp step({:trans, c}, {g, a, b}), do: [{g, a, c}, {g, c, b}]
  defp step(:left, {g, {:meet, x, _}, b}), do: [{g, x, b}]
  defp step(:right, {g, {:meet, _, y}, b}), do: [{g, y, b}]
  defp step(:both, {g, a, {:meet, x, y}}), do: [{g, a, x}, {g, a, y}]
  defp step(:inl, {g, a, {:join, x, _}}), do: [{g, a, x}]
  defp step(:inr, {g, a, {:join, _, y}}), do: [{g, a, y}]
  defp step(:casesOf, {g, {:join, x, y}, b}), do: [{g, x, b}, {g, y, b}]
  defp step(:exclude, {g, {:neg, x}, _}), do: [{g, top(), x}]

  defp step(:element, {g, a, b}), do: [{[{top(), bounded(a)} | lift(g)], {:var, 0}, up(b)}]

  defp step(:bindFst, {g, {:prod, x, y}, b}) do
    [{[{top(), bounded(x)} | lift(g)], {:prod, {:var, 0}, up(y)}, up(b)}]
  end

  defp step({:component, c, f}, {g, a, b}) do
    pair = fn x, y -> if f, do: {:prod, x, y}, else: {:prod, y, x} end
    [{g, top(), {:neg, inc(c, :bot)}}, {g, pair.(a, c), pair.(b, top())}]
  end

  defp step(:bindSnd, {g, {:prod, x, y}, b}) do
    [{[{top(), bounded(y)} | lift(g)], {:prod, up(x), {:var, 0}}, up(b)}]
  end

  defp step(:distribute, {g, {:prod, x, {:join, y, z}}, b}),
    do: [{g, {:prod, x, y}, b}, {g, {:prod, x, z}, b}]

  defp step(:neg, {g, {:neg, x}, {:neg, y}}), do: [{g, y, x}]
  defp step(:prod, {g, {:prod, x, y}, {:prod, u, v}}), do: [{g, x, u}, {g, y, v}]
  defp step(:arr, {g, {:arr, x, y}, {:arr, u, v}}), do: [{g, u, x}, {g, y, v}]
  defp step(:allR, {g, a, {:all, y}}), do: [{lift(g), up(a), y}]
  defp step({:allL, c}, {g, {:all, x}, b}), do: [{g, inst(x, c), b}]
  defp step({:exR, c}, {g, a, {:neg, {:all, {:neg, y}}}}), do: [{g, a, inst(y, c)}]
  defp step(:exL, {g, {:neg, {:all, {:neg, x}}}, b}), do: [{lift(g), x, up(b)}]
  defp step(:into, {g, a, {:join, {:neg, x}, y}}), do: [{g, {:meet, a, x}, y}]

  defp step(:intro, {g, a, {:join, {:neg, x}, y}}),
    do: ensure(uniform?(x), [{[{top(), x} | g], a, y}])

  defp step({:reflect, x, y}, {g, _, b}), do: ensure(b == inc(x, y), [{g, x, y}])
  defp step(:read, {g, a, b}), do: [{g, top(), inc(a, b)}]

  defp step({:fold, t}, {g, a, b}) do
    if b == mu(t) and positive?(t), do: [{g, a, inst(t, b)}], else: :fail
  end

  defp step({:unroll, t}, {g, a, b}) do
    if a == mu(t) and positive?(t), do: [{g, inst(t, a), b}], else: :fail
  end

  defp step({:fact, schema}, {g, _, b}) do
    {claim, premise} = Dependent.fact(schema)
    ensure(b == claim, [{g, top(), premise}])
  end

  defp step({:program, x, body}, {g, {:lam, e}, b}) do
    with ^e <- Annotation.erase(body), {y, ps} <- Annotation.infer(body, [x]) do
      [{g, {:arr, x, y}, b} | Enum.map(ps, fn {c, d} -> {g, c, d} end)]
    else
      _ -> :fail
    end
  end

  defp step({:reduce, n, l, t}, {g, _, b}) do
    if b == eqv(Symbolic.type(l), Symbolic.type(t)) and
         Symbolic.reduce(n, l) == Symbolic.reduce(n, t) do
      inputs(g, Symbolic.indices(l) ++ Symbolic.indices(t))
    else
      :fail
    end
  end

  defp step({:singletonOf, t}, {g, _, b}) do
    ensure(b == single(Symbolic.type(t)), inputs(g, Symbolic.indices(t)))
  end

  defp step({:compute, n}, {_, a, {:arr, x, y}}), do: ensure(Machine.computes?(n, a, x, y))
  defp step(:identity, {g, {:lam, {:var, 0}}, {:arr, x, y}}), do: [{g, x, y}]
  defp step({:literal, t}, {_, _, b}), do: ensure(b == single(t) and Machine.ground(t) != :error)

  defp step({:paired, x, y}, {g, _, b}) do
    ensure(b == single({:prod, x, y}), [{g, top(), single(x)}, {g, top(), single(y)}])
  end

  defp step({:mono, t, x, y}, {g, a, b}) do
    ensure(a == inst(t, x) and b == inst(t, y) and positive?(t), [{g, x, y}])
  end

  defp step({:replace, t, x, y}, {g, a, b}) do
    ensure(a == inst(t, x) and b == inst(t, y), [{g, x, y}, {g, y, x}])
  end

  defp step(_, _), do: :fail

  # One shared expansion budget across all branches, including failed ones.
  defp refute(_, []), do: true
  defp refute(0, _), do: false
  defp refute(_, [{[], _} | _]), do: false

  defp refute(n, [{[{s, a} = t | ts], seen} | rest]) do
    if {not s, a} in seen do
      refute(n - 1, rest)
    else
      next = Enum.map(expand(t), fn us -> {us ++ ts, [t | seen]} end)
      refute(n - 1, next ++ rest)
    end
  end

  defp expand({true, :bot}), do: []
  defp expand({s, {:neg, a}}), do: [[{not s, a}]]
  defp expand({true, {:meet, a, b}}), do: [[{true, a}, {true, b}]]
  defp expand({false, {:meet, a, b}}), do: [[{false, a}], [{false, b}]]
  defp expand({true, {:join, a, b}}), do: [[{true, a}], [{true, b}]]
  defp expand({false, {:join, a, b}}), do: [[{false, a}, {false, b}]]
  defp expand(_), do: [[]]
end
