defmodule ProofSTT.Foundation.Universes do
  @moduledoc """
  Independent replay of certificates in the large model. A context
  records each declared small universe as a hypothesis. The header
  can only declare the successive canonical universes, in order.
  """
  alias ProofSTT.Wire

  alias ProofSTT.Foundation.{
    Indexed,
    Omega,
    OmegaTypes,
    Quotients,
    UniverseBridge,
    UniverseReduction,
    UniverseStrata,
    UniverseTruth
  }

  import ProofSTT.Foundation.UniverseProgram
  import ProofSTT.Foundation.UniverseTypes

  import ProofSTT.Foundation.Types,
    only: [
      up: 1,
      funs: 0,
      total: 2,
      pi: 2,
      inst: 2,
      sigma: 2,
      single: 1,
      not_p: 1,
      inc: 2,
      eqv: 2,
      every: 2,
      typed: 2,
      same: 2,
      extend: 2
    ]

  @truth {:lit, nil}
  @x {:var, 0}
  @top {:neg, :bot}

  def check(text) do
    case Wire.decode_universes(text) do
      {:ok, c} -> if valid?(c), do: :accepted, else: :rejected
      :error -> :invalid
    end
  end

  def valid?({us, a, b, rs}) do
    ctx = Enum.map(us, &{@truth, small(&1)})
    canonical?(us, inner(0)) and replay(rs, [{0, {ctx, a, b}}])
  end

  defp canonical?([], _), do: true
  defp canonical?([x], x), do: true
  defp canonical?([x | xs], x), do: canonical?(xs, larger(x))
  defp canonical?(_, _), do: false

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
  defp under_value(n, g, a, p), do: fact(n + 1, extend(g, a), p)

  defp premises({:presentation, {:hide, us, x, y}}, _, {_, @truth, b}) do
    if canonical?(us, inner(0)) and b == UniverseReduction.expose(us, x, y),
      do: [{0, {Enum.map(us, &{@truth, small(&1)}), x, y}}],
      else: :fail
  end

  defp premises({:presentation, {:restore, us}}, _, {g, a, b}) do
    if canonical?(us, inner(0)) and g == Enum.map(us, &{@truth, small(&1)}),
      do: [fact(0, [], UniverseReduction.expose(us, a, b))],
      else: :fail
  end

  defp premises({:presentation, _}, _, _), do: :fail

  defp premises({:lower, r}, _, {_, a, b}), do: ensure(UniverseBridge.accepts?(r, a, b), [])

  defp premises(:numeral, _, {_, {:lit, v}, b}),
    do: ensure(OmegaTypes.numeral?(v) and b == numbers(), [])

  defp premises({:derived, :unbox}, n, {g, a, b}),
    do: [fact(n, g, small(a)), {n, {g, {:box, a}, {:box, b}}}]

  defp premises({op, _} = r, n, g) when op in [:order, :bind, :derived], do: Omega.shared(r, n, g)
  defp premises(:numeral, _, _), do: :fail

  defp premises(r, n, {g, @truth, b}) do
    case schema(r, n, g) do
      {^b, ps} -> ps
      _ -> :fail
    end
  end

  defp premises(_, _, _), do: :fail

  @doc "Reconstruct the theorem and all its proof obligations."
  def schema({:naming, r}, n, g), do: as_facts(n, g, naming(r))
  def schema({:data, r}, n, g), do: as_facts(n, g, data(r))
  def schema({:program, r}, n, g), do: execute(n, g, r)
  def schema({:reflect, r}, n, g), do: UniverseTruth.schema(r, n, g)
  def schema({:layer, r}, n, g), do: UniverseStrata.schema(r, n, g)
  def schema({:indexed, d, u, r}, n, g), do: Indexed.schema(d, u, r, n, g)
  def schema({:classes, r}, n, g), do: Quotients.schema(r, n, g)
  def schema({:tree, r}, n, g), do: tree(n, g, r)
  def schema({:map, r}, n, g), do: mapping(n, g, r)

  def schema({:formation, d, r}, n, g) do
    {t, ps} = formation(d, n, g, r)
    {named(d, t), [fact(n, g, closed(d)) | ps]}
  end

  defp as_facts(n, g, {p, ps}), do: {p, Enum.map(ps, &fact(n, g, &1))}

  defp execute(n, g, r) do
    case r do
      {:restrict, a} ->
        {inc(base(a), region()), []}

      {:smallBase, a} ->
        {small(base(a)), []}

      {:dependent, f, a, b} ->
        {typed({:lit, f}, contract(base(a), base(b))), [{n, {g, {:lit, f}, base(pi(a, b))}}]}

      {:total, f, a, b} ->
        {typed({:lit, f}, contract(base(a), base(up(b)))),
         [{n, {g, {:lit, f}, base(total(a, b))}}]}

      {:table, f, a, b} ->
        {typed(table(f, a), pi_space(a, b)), [fact(n, g, typed(f, contract(a, b)))]}

      {:recover, f, a, b} ->
        {typed(f, contract(a, b)),
         [fact(n, g, typed(f, funs())), fact(n, g, typed(table(f, a), pi_space(a, b)))]}

      {:compute, f, a, x} ->
        {eqv(app(table(f, a), x), output(f, x)),
         [fact(n, g, typed(f, funs())), fact(n, g, typed(x, a))]}

      {:specify, f, a, b, t} ->
        {represents(f, a, lambda(a, t)),
         [
           fact(n, g, typed(f, contract(a, b))),
           under_value(n, g, a, single(t)),
           {n + 1, {extend(g, a), b, t}}
         ]}

      {:verify, f, a, b, m} ->
        {typed(f, contract(a, b)),
         [fact(n, g, represents(f, a, m)), fact(n, g, typed(m, pi_space(a, b)))]}

      {:witness, f, a, m} ->
        {executable(a, m), [fact(n, g, represents(f, a, m))]}

      {:separate, a, t} ->
        {not_p(executable(a, lambda(a, t))),
         [{n, {g, funs(), a}}, under_value(n, g, funs(), not_p(eqv(output(@x, @x), t)))]}

      {:branch, x, p, q} ->
        {typed(flip(x, p, q), {:join, {:lit, p}, {:lit, q}}), []}

      {:flip, x, p, q} ->
        {not_p(eqv(x, flip(x, p, q))), [{n, {g, {:lit, p}, {:neg, {:lit, q}}}}]}
    end
  end

  defp naming(:outer), do: {closed(names()), []}
  defp naming({:least, s}), do: {closed(least(s)), [inc(s, names())]}
  defp naming({:contains, s}), do: {inc(s, least(s)), []}
  defp naming({:bound, s, d}), do: {inc(least(s), d), [closed(d), inc(s, d)]}
  defp naming(:large), do: {not_p(small(@top)), []}
  defp naming(:noAll), do: {not_p(small(names())), []}
  defp naming({:outside, a}), do: {inc({:box, a}, {:neg, a}), []}
  defp naming({:intro, d, a}), do: {typed({:box, a}, d), [named(d, a)]}
  defp naming({:read, d, x}), do: {named(d, read_set(x)), [closed(d), typed(x, d)]}
  defp naming({:smallOf, d, a}), do: {small(a), [named(d, a)]}
  defp naming({:asCode, a}), do: {named(names(), a), [small(a)]}
  defp naming({:decode, a}), do: {eqv(read_set({:box, a}), a), [small(a)]}
  defp naming({:encode, x}), do: {eqv({:box, read_set(x)}, x), [typed(x, names())]}
  defp naming({:move, d, e, a}), do: {named(e, a), [inc(d, e), named(d, a)]}
  defp naming({:classified, d}), do: {inc(d, names()), [closed(d)]}
  defp naming({:grow, d}), do: {closed(larger(d)), [closed(d)]}
  defp naming({:next, d}), do: {named(larger(d), d), [small(d)]}

  defp formation(d, n, g, r) do
    case r do
      :runtime ->
        {region(), []}

      :naturals ->
        {numbers(), []}

      :empty ->
        {:bot, []}

      {:literal, v} ->
        {{:lit, v}, []}

      {:arr, a, b} ->
        {{:arr, a, b}, []}

      {:sub, x, a} ->
        {x, [fact(n, g, named(d, a)), {n, {g, x, a}}]}

      {op, a, b} when op in [:join, :prod] ->
        {{op, a, b}, [fact(n, g, named(d, a)), fact(n, g, named(d, b))]}

      {:box, a} ->
        {{:box, a}, [fact(n, g, named(d, a))]}

      {:power, a} ->
        {power(a), [fact(n, g, named(d, a))]}

      {op, a, b} ->
        t =
          case op do
            :union -> {:iUnion, a, b}
            :sigma -> sigma(a, b)
            :pi -> pi_space(a, b)
            :w -> w(a, b)
          end

        {t, [fact(n, g, named(d, a)), under_value(n, g, a, named(up(d), b))]}
    end
  end

  defp data({:pair, a, b, x, y}),
    do: {typed({:prod, x, y}, sigma(a, b)), [typed(x, a), typed(y, inst(b, x))]}

  defp data({:left, a, b, p}), do: {typed(left(p), a), [typed(p, sigma(a, b))]}
  defp data({:right, a, b, p}), do: {typed(right(p), inst(b, left(p))), [typed(p, sigma(a, b))]}
  defp data({:eta, a, b, p}), do: {eqv({:prod, left(p), right(p)}, p), [typed(p, sigma(a, b))]}
  defp data({:betaL, x, y}), do: {eqv(left({:prod, x, y}), x), [single(x), single(y)]}
  defp data({:betaR, x, y}), do: {eqv(right({:prod, x, y}), y), [single(x), single(y)]}
  defp data({:equal, x, y}), do: {same(x, y), [single(x), eqv(x, y)]}
  defp data({:cast, b, x, y, t}), do: {typed(t, inst(b, y)), [eqv(x, y), typed(t, inst(b, x))]}
  defp data({:congr, b, x, y}), do: {eqv(inst(b, x), inst(b, y)), [eqv(x, y)]}
  defp data({:irrel, x, y}), do: {eqv(same(x, y), @truth), [same(x, y)]}

  defp mapping(n, g, r) do
    case r do
      {:intro, a, b, t} ->
        {typed(lambda(a, t), pi_space(a, b)),
         [fact(n, g, small(a)), under_value(n, g, a, typed(t, b))]}

      {:apply, a, b, f, x} ->
        as_facts(n, g, {typed(app(f, x), inst(b, x)), [typed(f, pi_space(a, b)), typed(x, a)]})

      {:beta, a, t, x} ->
        as_facts(n, g, {eqv(app(lambda(a, t), x), inst(t, x)), [small(sigma(a, t)), typed(x, a)]})

      {:eta, a, b, f} ->
        as_facts(n, g, {eqv(lambda(a, app(up(f), @x)), f), [typed(f, pi_space(a, b))]})

      {:ext, a, b, f, h} ->
        t = pi_space(a, b)

        {eqv(f, h),
         [
           fact(n, g, typed(f, t)),
           fact(n, g, typed(h, t)),
           under_value(n, g, a, eqv(app(up(f), @x), app(up(h), @x)))
         ]}
    end
  end

  defp tree(n, g, r) do
    case r do
      {:intro, a, b, x, f} ->
        as_facts(
          n,
          g,
          {typed({:prod, x, f}, w(a, b)), [typed(x, a), typed(f, inst(kids(b, w(a, b)), x))]}
        )

      {:unfold, a, b} ->
        {eqv(w(a, b), sigma(a, kids(b, w(a, b)))), []}

      {:induct, a, b, p} ->
        t = w(a, b)
        {every(t, p), [under_value(n + 1, extend(g, a), kids(b, refine(t, p)), at_node(p))]}

      {:compute, a, b, p, s, t} ->
        {typed(w_rec(a, b, s, t), inst(p, t)),
         [
           under_value(n, g, a, small(b)),
           fact(n, g, has_step(a, b, p, s)),
           fact(n, g, typed(t, w(a, b)))
         ]}

      {:function, a, b, p, s} ->
        {typed({:box, w_graph(a, b, s)}, pi_space(w(a, b), p)),
         [fact(n, g, small(a)), under_value(n, g, a, small(b)), fact(n, g, has_step(a, b, p, s))]}

      {:beta, a, b, p, s, x, f} ->
        {eqv(w_rec(a, b, s, {:prod, x, f}), plug_step(a, b, s, x, f)),
         [
           under_value(n, g, a, small(b)),
           fact(n, g, has_step(a, b, p, s)),
           fact(n, g, typed(x, a)),
           fact(n, g, typed(f, inst(kids(b, w(a, b)), x)))
         ]}

      {:increasing, a, b} ->
        {OmegaTypes.increasing(w_layer(a, b)), []}

      {:recursive, a, b, s} ->
        {OmegaTypes.increasing(rec_layer(a, b, s)), []}
    end
  end
end
