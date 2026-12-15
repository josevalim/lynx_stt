defmodule ProofSTT.Foundation.Ranked do
  @moduledoc """
  Mixed-level object terms. A variable is checked against the level assigned
  to its binder. Quoted closure bodies and environments never contain type
  variables. The only new term former at successor levels is a singleton box.
  """

  @binary [:join, :meet, :prod, :arr]
  @truth {:lit, nil}
  @x {:var, 0}
  @top {:neg, :bot}

  def truth, do: @truth
  def top, do: @top
  def diff(a, b), do: {:meet, a, {:neg, b}}
  def inter(i, a, b), do: {:neg, {:iUnion, i, a, {:neg, b}}}
  def ex(i, b), do: {:neg, {:all, i, {:neg, b}}}
  def squash(i, a), do: {:iUnion, i, a, @truth}
  def not_p(p), do: diff(@truth, p)
  def imp(p, q), do: {:join, not_p(p), q}
  def inc(i, a, b), do: not_p(squash(i, diff(a, b)))
  def eqv(i, a, b), do: {:meet, inc(i, a, b), inc(i, b, a)}
  def every(i, a, b), do: {:meet, @truth, inter(i, a, b)}
  def every_type(i, b), do: {:meet, @truth, {:all, i, b}}
  def single(i, a), do: {:iUnion, i, a, inc(i, up(a), @x)}
  def select(p, a), do: {:iUnion, 0, {:meet, @truth, p}, up(a)}
  def collect(i, p), do: {:iUnion, i, @top, select(p, @x)}
  def fiber(i, r, x), do: collect(i, inc(i, {:prod, up(x), @x}, up(r)))
  def box(a), do: {:box, a}
  def member(i, a, f), do: inc(i + 1, box(a), f)
  def universe(i), do: ex(i, box(@x))
  def decode_set(i, f), do: ex(i, select(member(i, @x, up(f)), @x))
  def power(i, a), do: ex(i, select(inc(i, @x, up(a)), box(@x)))
  def lift_set(i, a), do: {:iUnion, i, a, box(@x)}
  def sigma(i, a, b), do: {:iUnion, i, a, {:prod, @x, b}}

  def is_map_on(i, r, a, b),
    do: {:meet, inc(i, r, sigma(i, a, b)), every(i, a, single(i, fiber(i, up(r), @x)))}

  def pi_space(i, a, b), do: ex(i, select(is_map_on(i, @x, up(a), under(b)), box(@x)))
  def space(i, a, b), do: pi_space(i, a, up(b))
  def apply_to(i, f, x), do: fiber(i, decode_set(i, f), x)
  def typed(i, x, a), do: {:meet, single(i, x), inc(i, x, a)}

  # Transport individual points, leaving the argument of a dependent
  # family at its original level. Promoting a set differs from boxing it.
  def promote(i, k, a) when k >= i,
    do: Enum.reduce(i..(k - 1)//1, a, &lift_set/2)

  def lower(i, k, a) when k >= i,
    do: Enum.reduce((k - 1)..i//-1, a, &decode_set/2)

  def pack(i, j, x, y) do
    k = max(i, j)
    {:prod, promote(i, k, x), promote(j, k, y)}
  end

  def first(i, j, p) do
    k = max(i, j)
    collect(i, squash(k, {:meet, up(p), {:prod, promote(i, k, @x), @top}}))
  end

  def second(i, j, p) do
    k = max(i, j)
    collect(j, squash(k, {:meet, up(p), {:prod, @top, promote(j, k, @x)}}))
  end

  def mixed_sum(i, j, a, b), do: {:iUnion, i, a, pack(i, j, @x, b)}

  def section(i, j, r, a, b) do
    k = max(i, j)
    row = fiber(k, up(r), promote(i, k, @x))
    {:meet, inc(k, r, mixed_sum(i, j, a, b)), every(i, a, single(k, row))}
  end

  def mixed_pi(i, j, a, b),
    do: ex(max(i, j), select(section(i, j, @x, up(a), under(b)), box(@x)))

  def lambda(i, j, a, t), do: box(mixed_sum(i, j, a, t))

  def app(i, j, f, x) do
    k = max(i, j)
    lower(j, k, apply_to(k, f, promote(i, k, x)))
  end

  def height({op, a}) when op in [:neg, :box], do: height(a) + 1
  def height({:all, _, t}), do: height(t) + 1
  def height({:iUnion, _, a, b}), do: max(height(a), height(b)) + 1
  def height({op, a, b}) when op in @binary, do: max(height(a), height(b)) + 1
  def height(_), do: 1

  def total(a, b), do: diff({:arr, a, b}, {:iUnion, 0, a, {:arr, @x, :bot}})
  def returns(f, x, y), do: inc(0, f, total(x, y))
  def result_of(f, x), do: collect(0, returns(up(f), up(x), @x))
  def as_map(f, a), do: box(sigma(0, a, result_of(up(f), @x)))
  def realizes(f, a, r), do: {:meet, inc(0, f, total(a, @top)), eqv(1, as_map(f, a), r)}

  def mu(i, b), do: {:all, i, {:join, {:neg, select(inc(i, b, @x), @top)}, @x}}

  def increasing(i, b) do
    every_type(i, every_type(i, imp(inc(i, {:var, 1}, @x), inc(i, up(b), under(b)))))
  end

  def recursive(i, b), do: if(positive?(b), do: {:ok, mu(i, b)}, else: :error)

  # A singleton of a set can move to a disjoint singleton if the set grows.
  # Only invariant arguments can therefore pass through a box.
  def positive?(b), do: variance(b, 0, true)
  defp variance({:var, j}, n, p), do: j != n or p == true
  defp variance({:neg, a}, n, p), do: variance(a, n, flip(p))
  defp variance({:arr, a, b}, n, p), do: variance(a, n, flip(p)) and variance(b, n, p)
  defp variance({:all, _, b}, n, p), do: variance(b, n + 1, p)
  defp variance({:iUnion, _, a, b}, n, p), do: variance(a, n, p) and variance(b, n + 1, p)
  defp variance({:box, a}, n, _), do: variance(a, n, :invariant)
  defp variance({op, a, b}, n, p) when op in @binary, do: variance(a, n, p) and variance(b, n, p)
  defp variance(_, _, _), do: true

  defp flip(:invariant), do: :invariant
  defp flip(p), do: not p

  def base({:all, b}), do: {:all, 0, base(b)}
  def base({:iUnion, a, b}), do: {:iUnion, 0, base(a), base(b)}
  def base({:neg, a}), do: {:neg, base(a)}
  def base({op, a, b}) when op in @binary, do: {op, base(a), base(b)}
  def base(t), do: t

  def valid?(:bot, _, _), do: true
  def valid?({:lit, _}, _, i), do: i == 0
  def valid?({:var, n}, s, i), do: Enum.at(s, n) == i
  def valid?({:box, a}, s, i), do: i > 0 and valid?(a, s, i - 1)
  def valid?({:neg, a}, s, i), do: valid?(a, s, i)
  def valid?({:all, j, b}, s, i), do: valid?(b, [j | s], i)
  def valid?({:iUnion, j, a, b}, s, i), do: valid?(a, s, j) and valid?(b, [j | s], i)
  def valid?({:arr, _, _}, _, i) when i != 0, do: false
  def valid?({op, a, b}, s, i) when op in @binary, do: valid?(a, s, i) and valid?(b, s, i)

  def up(t), do: walk(t, 0, fn i, _ -> {:var, i + 1} end)
  def under(t), do: walk(t, 1, fn i, _ -> {:var, i + 1} end)
  def under_two(t), do: walk(t, 2, fn i, _ -> {:var, i + 1} end)

  def inst(t, x) do
    walk(t, 0, fn i, n ->
      if i == n, do: walk(x, 0, fn k, _ -> {:var, k + n} end), else: {:var, i - 1}
    end)
  end

  defp walk({:var, i}, n, f) when i >= n, do: f.(i, n)
  defp walk({:all, j, b}, n, f), do: {:all, j, walk(b, n + 1, f)}
  defp walk({:iUnion, j, a, b}, n, f), do: {:iUnion, j, walk(a, n, f), walk(b, n + 1, f)}
  defp walk({op, a}, n, f) when op in [:neg, :box], do: {op, walk(a, n, f)}
  defp walk({op, a, b}, n, f) when op in @binary, do: {op, walk(a, n, f), walk(b, n, f)}
  defp walk(t, _, _), do: t

  def lift(g), do: Enum.map(g, fn {i, a, b} -> {i, up(a), up(b)} end)
  def extend(g, i, a), do: [{0, @truth, single(i, @x)}, {i, @x, up(a)} | lift(g)]
end
