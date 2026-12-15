defmodule ProofSTT.Derive do
  @moduledoc false
  # The first two fields track the conclusion of an inclusion. Instructions
  # are accumulated as nested lists and checked after flattening and export.
  import ProofSTT.Algebra
  import ProofSTT.Dependent
  @top {:neg, :bot}
  @x {:var, 0}
  @y {:var, 1}

  def refl(a), do: {a, a, :refl}
  def hyp(i, p), do: {@top, p, {:hyp, i}}
  def auto(a, b), do: {a, b, :auto}
  def trans({a, b, p}, {b, c, q}), do: {a, c, [{:trans, b}, p, q]}
  def both({a, b, p}, {a, c, q}), do: {a, {:meet, b, c}, [:both, p, q]}

  def left({a, {:meet, b, _} = t, p}), do: {a, b, [{:trans, t}, p, :left, :refl]}
  def right({a, {:meet, _, c} = t, p}), do: {a, c, [{:trans, t}, p, :right, :refl]}
  def reflect({a, b, p}), do: {@top, inc(a, b), [{:reflect, a, b}, p]}
  def read({@top, {:arr, {:meet, a, {:neg, b}}, :bot}, p}), do: {a, b, [:read, p]}
  def le(d), do: read(right(d))

  def cut({@top, p, u}, k) do
    {a, b, v} = k.(hyp(0, p))
    {a, b, [{:cut, @top, p}, u, v]}
  end

  defp law(a, b, args) do
    {bind(a, args), bind(b, args), [{:schema, a, b, args}, {:bool, 24}]}
  end

  defp greatest(a), do: law(@x, @top, [a])

  defp contradiction({_, a, _} = p, q),
    do: trans(both(p, q), law({:meet, @x, {:neg, @x}}, :bot, [a]))

  defp by_contra(p, {@top, :bot, k}) do
    trans({@top, imp({:neg, p}, :bot), [:intro, k]}, law(imp({:neg, @x}, :bot), @x, [p]))
  end

  defp specialize({a, {:all, b} = t, p}, x),
    do: {a, inst(b, x), [{:trans, t}, p, {:allL, x}, :refl]}

  defp fact(s, {@top, p, u}) do
    {c, ^p} = fact(s)
    {@top, c, [{:fact, s}, u]}
  end

  defp literal(x), do: {@top, single(x), {:literal, x}}
  def constant(x), do: both(literal(x), reflect(refl(x)))

  defp paired({@top, _, p}, {@top, _, q}, x, y),
    do: {@top, single({:prod, x, y}), [{:paired, x, y}, p, q]}

  def precise(d) do
    {v, _, _} = le(d)
    both(left(d), reflect(refl(v)))
  end

  def cast(d, k) do
    cut(both(d, reflect(k)), fn h ->
      both(left(left(h)), reflect(trans(le(left(h)), read(right(h)))))
    end)
  end

  def instantiate(d, x) do
    {_, {:all, b} = a, _} = le(d)
    cast(d, {a, inst(b, x), [{:allL, x}, :refl]})
  end

  def quantify(d, v) do
    {_, a, p} = le(d)
    {@top, _, one} = left(d)
    s = specialize({@top, {:all, up(single(v))}, [:allR, one]}, :bot)
    both(s, reflect({v, {:all, a}, [:allR, p]}))
  end

  def abstract(d, env, body, domain, names, inner_names) do
    {y, b, _} = le(d)
    f = close(env, erase(body))
    s = fact({:capture, env, erase(body)}, names)

    {_, _, p} =
      cut(both(inner_names, d), fn h ->
        eval = {:evaluate, Enum.map(env, &up/1), body, @x}
        result = read(fact(eval, both(left(h), left(right(h)))))
        {^y, ^b, k} = le(right(h))
        trans(result, {{:arr, @x, y}, {:arr, @x, b}, [:arr, :refl, k]})
      end)

    both(s, reflect({f, pi(domain, b), [:allR, :intro, p]}))
  end

  defp at_argument(h, bound) do
    {f, {:join, {:neg, premise}, result} = t, p} = h
    {@top, ^premise, k} = bound
    {f, result, [{:trans, t}, p, :casesOf, :exclude, k, :refl]}
  end

  def invoke(d, u) do
    cut(both(d, u), fn h ->
      {x, _, _} = le(right(h))
      {f, {:arr, ^x, a}, _} = contract = at_argument(specialize(le(left(h)), x), right(h))
      fact({:invoke, f, x, a}, both(left(left(h)), both(left(right(h)), reflect(contract))))
    end)
  end

  def pack_pair(d, u, b) do
    cut(both(d, u), fn h ->
      {x, a, _} = le(left(h))
      {y, _, r} = le(right(h))
      tail = paired(left(right(h)), literal(nil), y, nil)
      s = paired(left(left(h)), tail, x, {:prod, y, nil})
      v = tuple(x, y)
      {_, _, q} = trans(greatest(v), left(h))
      both(s, reflect({v, sum(a, b), [{:exR, x}, :both, q, :prod, :refl, :prod, r, :refl]}))
    end)
  end

  def unpack(d, a, b) do
    {p, _, _} = le(d)
    fact({:unpack, p, a, b}, d)
  end

  def equal(u) do
    both(literal(nil), reflect(both(refl(nil), trans(greatest(nil), u))))
  end

  def equal_refl(x), do: equal(both(reflect(refl(x)), reflect(refl(x))))
  def symmetry(h), do: both(right(h), left(h))

  def chain(h, k) do
    both(
      reflect(trans(read(left(h)), read(left(k)))),
      reflect(trans(read(right(k)), read(right(h))))
    )
  end

  def replace(motive, h) do
    {x, y, u} = read(left(h))
    {^y, ^x, v} = read(right(h))
    {inst(motive, x), inst(motive, y), [{:replace, motive, x, y}, u, v]}
  end

  def congr(motive, h),
    do: both(reflect(replace(motive, h)), reflect(replace(motive, symmetry(h))))

  # Extract equality from a typed proof. Its name must be inhabited.
  def read_eq({@top, t, _} = d) do
    cut(d, fn _ ->
      h = hyp(1, t)
      {p, eq, _} = pos = right(le(h))
      neg = trans(greatest(p), hyp(0, {:neg, eq}))
      by_contra(eq, contradiction(reflect(contradiction(pos, neg)), left(left(h))))
    end)
  end

  # If x is a nonempty subset of singleton y, split y at x and rule
  # out the disjoint case. This uses only Boolean reasoning and inclusion.
  def singleton_eq(d, s) do
    {x, y, _} = le(d)
    choices = specialize(right(s), x)
    {@top, facts, _} = k = both(d, choices)

    cut(k, fn h ->
      g = hyp(1, facts)
      a = inc(y, x)
      b = inc(y, {:neg, x})

      excl =
        trans(
          both(right(g), hyp(0, {:neg, a})),
          law({:meet, {:join, @x, @y}, {:neg, @x}}, @y, [a, b])
        )

      {_, _, r} = read(excl)
      neg = trans(law(@x, {:neg, {:neg, @x}}, [x]), {{:neg, {:neg, x}}, {:neg, y}, [:neg, r]})
      impossible = reflect(contradiction(le(left(g)), neg))
      both(right(left(h)), by_contra(a, contradiction(impossible, left(left(left(g))))))
    end)
  end

  def proof_eq(d) do
    {_, t, _} = le(d)
    singleton_eq(cast(d, {t, nil, [:left, :refl]}), literal(nil))
  end

  def beta(body, u, abstract_exact, domain) do
    {x, _, _} = le(u)
    {@top, t, p} = body
    all = {@top, every(domain, t), [:allR, :intro, p]}
    sub = at_argument(specialize(all, x), u)
    equal(singleton_eq(invoke(abstract_exact, u), left(sub)))
  end
end
