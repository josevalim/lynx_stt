defmodule ProofSTT.Foundation.Types do
  @moduledoc """
  Closure-based syntax. A value binder adds a singleton at index 0.
  A type binder adds an arbitrary set there. The syntax of the body is
  always finite, including for types constructed by Elixir functions.
  """
  @binary [:join, :meet, :prod, :arr]
  @truth {:lit, nil}
  @top {:neg, :bot}
  @x {:var, 0}

  def top, do: @top
  def truth, do: @truth
  def funs, do: {:arr, :bot, :bot}
  def atom(name), do: {:lit, {:atom, name}}
  def lam(body, env \\ []), do: {:lit, {:closure, body, env}}
  def diff(a, b), do: {:meet, a, {:neg, b}}
  def inter(a, b), do: {:neg, {:iUnion, a, {:neg, b}}}
  def ex(b), do: {:neg, {:all, {:neg, b}}}
  def squash(a), do: {:iUnion, a, @truth}
  def not_p(p), do: diff(@truth, p)
  def imp(p, q), do: {:join, not_p(p), q}
  def inc(a, b), do: not_p(squash(diff(a, b)))
  def mem(x, a), do: squash({:meet, x, a})
  def same(x, y), do: mem(x, y)
  def eqv(a, b), do: {:meet, inc(a, b), inc(b, a)}
  def every(a, b), do: {:meet, @truth, inter(a, b)}
  def every_type(b), do: {:meet, @truth, {:all, b}}
  def when_true(p, a), do: {:iUnion, p, up(a)}
  def single(a), do: {:iUnion, a, inc(up(a), @x)}
  def typed(x, a), do: {:meet, single(x), inc(x, a)}

  def total(a, b), do: diff({:arr, a, b}, {:iUnion, a, {:arr, @x, :bot}})
  def totality(a), do: total(a, @top)
  def returns(f, x, y), do: inc(f, total(x, y))
  def fails_at(f, x), do: not_p(inc(f, {:arr, x, @top}))
  def diverges_at(f, x), do: inc(f, {:arr, x, :bot})
  def pi(a, b), do: {:meet, funs(), inter(a, total(@x, b))}
  def partial_pi(a, b), do: {:meet, funs(), inter(a, {:arr, @x, b})}
  def sigma(a, b), do: {:iUnion, a, {:prod, @x, b}}
  def refinement(a, p), do: {:iUnion, a, when_true(p, @x)}
  def collect(p), do: refinement(@top, p)
  def image(f, x), do: collect(returns(up(f), up(x), @x))
  def domain(f), do: collect(squash(image(up(f), @x)))
  def range(f), do: {:iUnion, @top, image(up(f), @x)}
  def graph_on(f, a), do: sigma(a, image(up(f), @x))
  def graph(f), do: graph_on(f, @top)
  def errors(f), do: collect(fails_at(up(f), @x))
  def behavioral(f, g), do: {:meet, eqv(graph(f), graph(g)), eqv(errors(f), errors(g))}
  def approximates(x, y), do: inc({:arr, y, :bot}, {:arr, x, :bot})
  def contextual(x, y), do: eqv({:arr, y, :bot}, {:arr, x, :bot})

  def action(rel, f, x, g, y) do
    together = squash({:meet, {:prod, image(f, x), image(g, y)}, rel})
    {:join, fails_at(g, y), {:join, diverges_at(f, x), together}}
  end

  def simulation_body do
    rel = {:var, 2}
    x = {:var, 1}
    y = @x
    head = {:lit, {:recList, nil, {:var, 1}, []}}
    tail = {:lit, {:recList, nil, {:var, 2}, []}}
    l = inc(x, @truth)
    r = inc(y, @truth)
    shape = {:meet, imp(l, r), imp(r, l)}
    parts = {:join, r, {:meet, action(rel, head, x, head, y), action(rel, tail, x, tail, y)}}
    calls = every(@top, action(up(rel), up(x), @x, up(y), @x))
    p = {:meet, shape, {:meet, parts, calls}}
    {:iUnion, @top, {:iUnion, @top, when_true(p, {:prod, x, y})}}
  end

  def simulation, do: nu(simulation_body())

  def strict_domain(a), do: refinement(funs(), inc(domain(@x), up(a)))
  def strict_codomain(b), do: refinement(funs(), inc(range(@x), up(b)))
  def success(a, b), do: {:meet, {:arr, a, b}, strict_domain(a)}
  def strong(a, b), do: {:meet, {:arr, a, b}, strict_codomain(b)}

  @doc "An equivalent strictness test using only ordinary arrows and type quantification."
  def on_success(a, b) do
    d = {:meet, up(a), @x}
    {:meet, funs(), {:all, {:join, {:neg, {:arr, d, @top}}, {:arr, d, up(b)}}}}
  end

  def input_bound(a), do: on_success({:neg, a}, :bot)
  def output_bound(b), do: on_success(@top, b)

  @doc """
  Translate every indexed union into type quantification and a test for
  inhabitation with constant body Top. Use this to compute the endpoints
  of proofs emitted by the Lean --constant-body command.
  """
  def constant_body({:iUnion, a, b}) do
    x = {:var, 1}
    split = {:meet, present({:meet, x, @x}), present(diff(x, @x))}
    atomic = {:meet, present(@x), {:all, {:neg, split}}}
    inside = {:neg, present(diff(@x, up(constant_body(a))))}
    ex({:meet, atomic, {:meet, inside, constant_body(b)}})
  end

  def constant_body({op, a}) when op in [:all, :neg], do: {op, constant_body(a)}
  def constant_body({op, a, b}) when op in @binary, do: {op, constant_body(a), constant_body(b)}
  def constant_body(t), do: t
  defp present(a), do: {:iUnion, a, @top}

  def implements(f, a, r), do: {:meet, inc(f, totality(a)), eqv(graph_on(f, a), r)}
  def fiber(r, x), do: collect(inc({:prod, up(x), @x}, up(r)))
  def fst(p), do: collect({:iUnion, @top, inc({:prod, {:var, 1}, @x}, p |> up() |> up())})
  def snd(p), do: collect({:iUnion, @top, inc({:prod, @x, {:var, 1}}, p |> up() |> up())})

  def mu(b), do: {:all, {:join, {:neg, when_true(inc(b, @x), @top)}, @x}}
  def nu(b), do: ex(when_true(inc(@x, b), @x))
  def corecursive(b), do: if(positive?(b), do: {:ok, nu(b)}, else: :error)
  def recursive(b), do: if(positive?(b), do: {:ok, mu(b)}, else: :error)
  def list_of(a), do: mu({:join, @truth, {:prod, up(a), @x}})
  def cons_at(b), do: b |> under() |> under() |> inst({:prod, @x, {:var, 1}})

  def scoped?({:var, i}, n), do: is_integer(i) and i >= 0 and i < n
  def scoped?({:neg, a}, n), do: scoped?(a, n)
  def scoped?({:all, b}, n), do: scoped?(b, n + 1)
  def scoped?({:iUnion, a, b}, n), do: scoped?(a, n) and scoped?(b, n + 1)
  def scoped?({op, a, b}, n) when op in @binary, do: scoped?(a, n) and scoped?(b, n)
  def scoped?(:bot, _), do: true
  def scoped?({:lit, _}, _), do: true
  def scoped?(_, _), do: false

  def positive?(a), do: variance(a, 0, true)
  defp variance({:var, i}, n, p), do: i != n or p
  defp variance({:neg, a}, n, p), do: variance(a, n, not p)
  defp variance({:arr, a, b}, n, p), do: variance(a, n, not p) and variance(b, n, p)
  defp variance({:all, b}, n, p), do: variance(b, n + 1, p)
  defp variance({:iUnion, a, b}, n, p), do: variance(a, n, p) and variance(b, n + 1, p)
  defp variance({op, a, b}, n, p) when op in @binary, do: variance(a, n, p) and variance(b, n, p)
  defp variance(_, _, _), do: true

  # All operations on open syntax use this same capture-avoiding walk.
  def up(t), do: walk(t, 0, fn i, _ -> {:var, i + 1} end)
  def under(t), do: walk(t, 1, fn i, _ -> {:var, i + 1} end)

  @doc "Exchange the two innermost free slots below all intervening binders."
  def swap(t) do
    walk(t, 0, fn i, n ->
      case i - n do
        0 -> {:var, n + 1}
        1 -> {:var, n}
        _ -> {:var, i}
      end
    end)
  end

  @doc "Replace one free slot, preserving the numbering of all others."
  def replace_free(t, slot, replacement) do
    walk(t, 0, fn i, n -> if i == n + slot, do: shift(replacement, n), else: {:var, i} end)
  end

  def inst(t, x),
    do:
      walk(t, 0, fn i, n ->
        if i == n, do: shift(x, n), else: {:var, i - 1}
      end)

  def bind(t, args), do: walk(t, 0, fn i, n -> shift(Enum.at(args, i - n, :bot), n) end)
  @doc "Insert a fresh slot after the k innermost variables."
  def insert(t, k), do: walk(t, k, fn i, _ -> {:var, i + 1} end)

  @doc "Substitute leading variables and preserve the outer context."
  def plug(t, args) do
    k = length(args)

    walk(t, 0, fn i, n ->
      if i - n < k, do: shift(Enum.at(args, i - n), n), else: {:var, i - k}
    end)
  end

  defp shift(t, 0), do: t
  defp shift(t, k), do: walk(t, 0, fn i, _ -> {:var, i + k} end)
  defp walk({:var, i}, n, f) when i >= n, do: f.(i, n)
  defp walk({:all, b}, n, f), do: {:all, walk(b, n + 1, f)}
  defp walk({:iUnion, a, b}, n, f), do: {:iUnion, walk(a, n, f), walk(b, n + 1, f)}
  # Both extended unranked grammars reuse this walk for boxes.
  defp walk({op, b}, n, f) when op in [:neg, :box], do: {op, walk(b, n, f)}
  defp walk({op, a, b}, n, f) when op in @binary, do: {op, walk(a, n, f), walk(b, n, f)}
  defp walk(t, _, _), do: t

  def lift(g), do: Enum.map(g, fn {a, b} -> {up(a), up(b)} end)
  def extend(g, a), do: [{@truth, single(@x)}, {@x, up(a)} | lift(g)]

  # The old arrow was unrestricted at the empty domain.
  def embed(nil), do: @truth
  def embed({:atom, a}), do: atom(a)
  def embed({:lam, b}), do: lam(b)
  def embed({:arr, a, b}), do: inter(embed(a), total(@x, up(embed(b))))
  def embed({op, a, b}) when op in @binary, do: {op, embed(a), embed(b)}
  def embed({op, a}) when op in [:neg, :all], do: {op, embed(a)}
  def embed(t), do: t
end
