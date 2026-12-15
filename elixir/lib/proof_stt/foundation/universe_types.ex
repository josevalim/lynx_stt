defmodule ProofSTT.Foundation.UniverseTypes do
  @moduledoc """
  Larger relative universe model. The same grammar as Omega uses a
  partial box. Evidence for smallness is required to decode a name.
  All constructors here expand to tuples of ordinary type syntax.
  """

  import ProofSTT.Foundation.Types,
    only: [
      up: 1,
      under: 1,
      insert: 2,
      plug: 2,
      inst: 2,
      sigma: 2,
      single: 1,
      ex: 1,
      inc: 2,
      squash: 1,
      every: 2,
      every_type: 1,
      imp: 2,
      typed: 2
    ]

  import ProofSTT.Foundation.OmegaTypes, only: [select: 2, guard: 2, collect: 1, fiber: 2, mu: 1]

  @truth {:lit, nil}
  @top {:neg, :bot}
  @x {:var, 0}
  @y {:var, 1}

  def small(a), do: squash({:box, a})
  def named(d, a), do: squash({:meet, d, {:box, a}})
  def names, do: ex({:box, @x})
  def read_set(z), do: ex(select(named(up(z), @x), @x))
  def power(a), do: ex(select(inc(@x, up(a)), {:box, @x}))
  def numbers, do: mu({:join, @truth, {:prod, @truth, @x}})

  def region do
    leaves = {:neg, {:join, {:prod, @top, @top}, names()}}
    mu({:join, leaves, {:prod, @x, @x}})
  end

  def refine(a, p), do: {:iUnion, a, select(p, @x)}
  def app(f, x), do: fiber(read_set(f), x)
  def pi_space(a, b), do: refine(power(sigma(a, b)), every(up(a), single(app(@y, @x))))
  def lambda(a, r), do: {:box, sigma(a, r)}
  def left(p), do: collect(squash({:meet, {:prod, @x, @top}, up(p)}))
  def right(p), do: collect(squash({:meet, {:prod, @top, @x}, up(p)}))

  defp every_in(d, p), do: every_type(imp(named(up(d), @x), p))

  def closed(d) do
    d1 = up(d)
    d2 = up(d1)
    row = fiber(@y, @x)
    subsets = every_in(d, every_type(imp(inc(@x, @y), named(d2, @x))))
    products = every_in(d, every_in(d1, named(d2, {:prod, @y, @x})))
    powers = every_in(d, named(d1, power(@x)))

    unions =
      every_in(d, every_type(imp(every(@y, named(up(d2), row)), named(d2, {:iUnion, @y, row}))))

    {:meet, inc(d, names()),
     {:meet, named(d, region()), {:meet, subsets, {:meet, products, {:meet, powers, unions}}}}}
  end

  def least(s), do: {:all, guard({:meet, closed(@x), inc(up(s), @x)}, @x)}
  def larger(d), do: least({:join, d, {:box, d}})
  def inner(0), do: least(:bot)
  def inner(i) when is_integer(i) and i > 0, do: larger(inner(i - 1))
  def levels(n), do: Enum.map(0..(n - 1)//1, &inner/1)

  def w_layer(a, b), do: sigma(up(a), pi_space(under(b), {:var, 2}))
  def w(a, b), do: mu(w_layer(a, b))

  # In the step, 0 is the graph of results, 1 the children and 2 the label.
  def rec_layer(a, b, s) do
    children = pi_space(under(b), w(a, b) |> up() |> up() |> up())
    rows = pi_space(up(under(b)), {:iUnion, app(@y, @x), fiber({:var, 4}, @x)})
    out = {:prod, {:prod, {:var, 2}, @y}, insert(s, 3)}
    {:iUnion, up(a), {:iUnion, children, {:iUnion, rows, out}}}
  end

  def w_graph(a, b, s), do: mu(rec_layer(a, b, s))
  def w_rec(a, b, s, t), do: fiber(w_graph(a, b, s), t)
  def kids(b, t), do: pi_space(b, up(up(t)))

  def answers(b, p),
    do: pi_space(up(b), {:iUnion, app(@y, @x), p |> under() |> under() |> under()})

  def at_node(p), do: inst(up_under(p, 2), {:prod, @y, @x})
  defp at_parent(p), do: inst(up_under(p, 3), {:prod, {:var, 2}, @y})
  defp up_under(p, 0), do: p
  defp up_under(p, i), do: up_under(under(p), i - 1)

  def has_step(a, b, p, s) do
    every(a, every(kids(b, w(a, b)), every(answers(b, p), typed(s, at_parent(p)))))
  end

  def plug_step(a, b, s, x, f) do
    results = lambda(inst(b, x), fiber(up(w_graph(a, b, s)), app(up(f), @x)))
    plug(s, [results, f, x])
  end
end
