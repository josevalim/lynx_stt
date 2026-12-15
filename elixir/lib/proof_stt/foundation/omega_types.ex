defmodule ProofSTT.Foundation.OmegaTypes do
  @moduledoc """
  Mixed pairs and componentwise boxes at the limit of finite ranks.
  Rank tests, decoding and dependent functions expand to the ordinary
  constructors of the algebra. An index is itself a term here.
  """
  import ProofSTT.Foundation.Types,
    only: [
      up: 1,
      under: 1,
      single: 1,
      diff: 2,
      ex: 1,
      inc: 2,
      squash: 1,
      every: 2,
      every_type: 1,
      imp: 2
    ]

  @truth {:lit, nil}
  @x {:var, 0}
  @top {:neg, :bot}
  @binary [:join, :meet, :prod, :arr]

  def valid?(:bot, _), do: true
  def valid?({:var, i}, n), do: i >= 0 and i < n
  def valid?({:lit, _}, _), do: true
  def valid?({op, b}, n) when op in [:box, :neg], do: valid?(b, n)
  def valid?({:all, b}, n), do: valid?(b, n + 1)
  def valid?({:iUnion, a, b}, n), do: valid?(a, n) and valid?(b, n + 1)
  def valid?({op, a, b}, n) when op in @binary, do: valid?(a, n) and valid?(b, n)

  def depth({op, b}) when op in [:box, :neg, :all], do: depth(b) + 1
  def depth({op, a, b}) when op in [:iUnion | @binary], do: max(depth(a), depth(b)) + 1
  def depth(_), do: 1

  def positive?(a), do: variance(a, 0, true)
  defp variance({:var, j}, n, p), do: j != n or p == true
  defp variance({:neg, a}, n, p), do: variance(a, n, flip(p))
  defp variance({:arr, a, b}, n, p), do: variance(a, n, flip(p)) and variance(b, n, p)
  defp variance({:all, b}, n, p), do: variance(b, n + 1, p)
  defp variance({:iUnion, a, b}, n, p), do: variance(a, n, p) and variance(b, n + 1, p)
  defp variance({:box, a}, n, _), do: variance(a, n, :invariant)
  defp variance({op, a, b}, n, p) when op in @binary, do: variance(a, n, p) and variance(b, n, p)
  defp variance(_, _, _), do: true
  defp flip(:invariant), do: :invariant
  defp flip(p), do: not p

  def numeral?(nil), do: true
  def numeral?({:cons, nil, x}), do: numeral?(x)
  def numeral?(_), do: false
  def encode(0), do: nil
  def encode(i) when i > 0, do: {:cons, nil, encode(i - 1)}
  def successor(j), do: {:prod, @truth, j}

  def select(p, a), do: {:iUnion, {:meet, @truth, p}, up(a)}
  def guard(p, a), do: {:join, {:neg, select(p, @top)}, a}
  def collect(p), do: {:iUnion, @top, select(p, @x)}
  def fiber(r, x), do: collect(inc({:prod, up(x), @x}, up(r)))
  def for_sets(d, b), do: {:all, guard(inc(@x, up(d)), b)}
  def for_values(d, a, b), do: {:iUnion, {:meet, d, a}, b}
  def some_set(d, b), do: {:neg, for_sets(d, {:neg, b})}
  def mu(b), do: {:all, guard(inc(b, @x), @x)}
  def increasing(b), do: every_type(every_type(imp(inc({:var, 1}, @x), inc(up(b), under(b)))))

  def changed(a), do: diff({:box, @top}, {:box, {:neg, a}})
  def peers(a), do: collect(squash({:meet, changed(@x), changed(up(a))}))
  def next(a), do: peers(changed(a))
  def region(0), do: peers(@truth)
  def region(i) when i > 0, do: next(region(i - 1))

  def ladder(r) do
    step = {:prod, successor({:var, 1}), next(peers(@x))}
    {:join, {:prod, @truth, region(0)}, {:iUnion, @top, {:iUnion, fiber(up(r), @x), step}}}
  end

  def ranks, do: mu(ladder(@x))
  def rank_at(j), do: fiber(ranks(), j)
  def numbers, do: collect(squash(rank_at(@x)))
  def homogeneous, do: {:iUnion, numbers(), rank_at(@x)}
  def box_in(d, t), do: {:meet, next(d), {:box, t}}
  def universe_at(d), do: {:meet, next(d), ex({:box, @x})}
  def member(d, a, f), do: inc(box_in(d, a), f)
  def read_at(d, f), do: ex(select(member(up(d), @x, up(f)), {:meet, up(d), @x}))
  def decode(f), do: {:iUnion, numbers(), read_at(rank_at(@x), up(f))}
  def promote(d, a), do: {:iUnion, {:meet, d, a}, box_in(up(d), @x)}
  def sigma(d, a, b), do: for_values(d, a, {:prod, @x, {:meet, up(d), b}})

  def is_map_on(d, r, a, b) do
    {:meet, inc(r, sigma(d, a, b)), every({:meet, d, a}, single(fiber(up(r), @x)))}
  end

  def pi_space(d, a, b) do
    some_set(d, select(is_map_on(up(d), @x, up(a), under(b)), box_in(up(d), @x)))
  end

  def lambda(d, a, t), do: box_in(d, sigma(d, a, t))
  def app(f, x), do: fiber(decode(f), x)
end
