defmodule ProofSTT.Foundation.Indexed do
  @moduledoc """
  Compile an indexed signature into sums, maps and a least fixed point.
  Tags are strings. Recursive occurrences are introduced exclusively in
  the codomain of the map of children.
  """
  import ProofSTT.Foundation.Types,
    only: [
      up: 1,
      under: 1,
      insert: 2,
      replace_free: 3,
      inst: 2,
      plug: 2,
      inc: 2,
      eqv: 2,
      every: 2,
      single: 1,
      typed: 2,
      sigma: 2
    ]

  import ProofSTT.Foundation.OmegaTypes,
    only: [valid?: 2, mu: 1, select: 2, fiber: 2, increasing: 1]

  import ProofSTT.Foundation.UniverseTypes

  @truth {:lit, nil}
  @top {:neg, :bot}
  @x {:var, 0}
  @y {:var, 1}

  defp tags(xs), do: Enum.map(xs, & &1.tag)

  def signature?(d, n) do
    valid?(d.indices, n) and Enum.uniq_by(d.constructors, & &1.tag) == d.constructors and
      Enum.all?(d.constructors, fn k ->
        valid?(k.fields, n) and valid?(k.result, n + 1) and valid?(k.arity, n + 1) and
          valid?(k.request, n + 2)
      end)
  end

  defp complete?(d, n, p, bs) do
    valid?(p, n + 1) and tags(bs) == tags(d.constructors) and
      Enum.all?(bs, &valid?(&1.rhs, n + 3))
  end

  defp allowed?(d, _, {:intro, k, _, _}), do: k in d.constructors
  defp allowed?(_, n, {:induct, p}), do: valid?(p, n + 1)
  defp allowed?(d, n, {:compute, p, bs, _}), do: complete?(d, n, p, bs)
  defp allowed?(d, n, {:function, p, bs}), do: complete?(d, n, p, bs)
  defp allowed?(d, n, {:beta, p, bs, k, _, _}), do: k in d.constructors and complete?(d, n, p, bs)
  defp allowed?(_, _, _), do: true

  def spec(d, u) do
    cases =
      List.foldr(d.constructors, @truth, fn k, acc ->
        req = every(k.arity, typed(k.request, up(up(d.indices))))
        result = {:meet, typed(k.result, up(d.indices)), {:meet, named(up(u), k.arity), req}}
        {:meet, {:meet, named(u, k.fields), every(k.fields, result)}, acc}
      end)

    {:meet, closed(u), {:meet, named(u, d.indices), cases}}
  end

  defp tag(k), do: {:lit, {:atom, k.tag}}
  defp label(k), do: {:prod, k.result, {:prod, tag(k), @x}}
  def node_at(k, x, f), do: {:prod, inst(label(k), x), f}
  defp indexed_by(i), do: {:prod, {:prod, i, @top}, @top}
  defp alternatives(d, f), do: List.foldr(d.constructors, :bot, &{:join, f.(&1), &2})
  defp labels(d), do: alternatives(d, &{:iUnion, &1.fields, label(&1)})

  defp dispatch(d, slot, f) do
    rest = right({:var, slot})

    alternatives(d, fn k ->
      select(inc(left(rest), tag(k)), f.(k, right(rest)))
    end)
  end

  defp ports(d), do: dispatch(d, 0, &replace_free(&1.arity, 0, &2))
  defp filter(d), do: dispatch(d, 1, &indexed_by(replace_free(&1.request, 1, &2)))
  defp branch(bs, k), do: Enum.find(bs, &(&1.tag == k.tag)).rhs
  defp action(d, bs), do: dispatch(d, 2, &replace_free(branch(bs, &1), 2, &2))

  defp layer(d) do
    sigma(up(labels(d)), pi_space(under(ports(d)), {:meet, {:var, 2}, insert(filter(d), 2)}))
  end

  def all(d), do: mu(layer(d))
  def at_index(d, i), do: {:meet, all(d), indexed_by(i)}
  defp args(b, c, t), do: pi_space(b, {:meet, up(up(t)), c})
  def children(k, t), do: args(k.arity, indexed_by(k.request), t)

  defp inputs(d, k, x, f), do: [typed(x, k.fields), typed(f, inst(children(k, all(d)), x))]
  def run(d, bs, t), do: w_rec(labels(d), ports(d), action(d, bs), t)
  defp graph(d, bs), do: w_graph(labels(d), ports(d), action(d, bs))
  def recursor(d, bs), do: lambda(all(d), fiber(up(graph(d, bs)), @x))

  def rhs(d, bs, k, x, f) do
    results = lambda(inst(k.arity, x), fiber(up(graph(d, bs)), app(up(f), @x)))
    plug(branch(bs, k), [results, f, x])
  end

  defp cases(d, p) do
    Enum.map(d.constructors, fn k ->
      node = {:prod, up(label(k)), @x}
      parent = inst(under(under(p)), node)
      every(k.fields, every(children(k, refine(all(d), p)), parent))
    end)
  end

  defp steps(d, p, bs) do
    Enum.map(d.constructors, fn k ->
      node = {:prod, up(up(label(k))), @y}
      parent = inst(under(under(under(p))), node)
      result = every(answers(k.arity, p), typed(branch(bs, k), parent))
      every(k.fields, every(children(k, all(d)), result))
    end)
  end

  defp rule(d, u, :form), do: {named(u, all(d)), []}
  defp rule(d, u, {:fiber, i}), do: {named(u, at_index(d, i)), [typed(i, d.indices)]}

  defp rule(d, _, {:intro, k, x, f}),
    do: {typed(node_at(k, x, f), at_index(d, inst(k.result, x))), inputs(d, k, x, f)}

  defp rule(d, _, {:forget, t, i}), do: {typed(t, all(d)), [typed(t, at_index(d, i))]}
  defp rule(d, _, {:index, t}), do: {typed(left(left(t)), d.indices), [typed(t, all(d))]}

  defp rule(d, _, {:indexEq, t, i}),
    do: {eqv(left(left(t)), i), [typed(t, at_index(d, i)), single(i)]}

  defp rule(d, _, :unfold),
    do: {eqv(all(d), sigma(labels(d), args(ports(d), filter(d), all(d)))), []}

  defp rule(d, _, :increasing), do: {increasing(layer(d)), []}
  defp rule(d, _, {:induct, p}), do: {every(all(d), p), cases(d, p)}

  defp rule(d, _, {:compute, p, bs, t}),
    do: {typed(run(d, bs, t), inst(p, t)), [typed(t, all(d)) | steps(d, p, bs)]}

  defp rule(d, _, {:function, p, bs}),
    do: {typed(recursor(d, bs), pi_space(all(d), p)), steps(d, p, bs)}

  defp rule(d, _, {:beta, p, bs, k, x, f}),
    do:
      {eqv(run(d, bs, node_at(k, x, f)), rhs(d, bs, k, x, f)),
       inputs(d, k, x, f) ++ steps(d, p, bs)}

  def schema(d, u, r, n, g) do
    if signature?(d, n) and allowed?(d, n, r) do
      {t, ps} = rule(d, u, r)
      {t, Enum.map([spec(d, u) | ps], &{n, {g, @truth, &1}})}
    else
      :fail
    end
  end
end
