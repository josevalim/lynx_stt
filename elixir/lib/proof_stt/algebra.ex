defmodule ProofSTT.Algebra do
  @moduledoc """
  Type expressions as finite Elixir terms. Constructors such as pi, sigma and
  mu expand to the same eleven tags accepted by the wire codec.
  """

  @binary [:join, :meet, :prod, :arr]
  @top {:neg, :bot}
  @x {:var, 0}

  def top, do: @top
  def imp(a, b), do: {:join, {:neg, a}, b}
  def ex(b), do: {:neg, {:all, {:neg, b}}}
  def inc(a, b), do: {:arr, {:meet, a, {:neg, b}}, :bot}
  def eqv(a, b), do: {:meet, inc(a, b), inc(b, a)}
  def prop(p), do: {:join, inc(p, :bot), inc(@top, p)}
  def every_prop(b), do: {:all, imp(prop(@x), b)}

  def single(a) do
    {:meet, {:neg, inc(a, :bot)}, {:all, {:join, inc(up(a), @x), inc(up(a), {:neg, @x})}}}
  end

  def bounded(a), do: {:meet, single(@x), inc(@x, up(a))}
  def every(a, b), do: {:all, imp(bounded(a), b)}
  def some_val(a, b), do: ex({:meet, bounded(a), b})
  def pi(a, b), do: every(a, {:arr, @x, b})
  def sigma(a, b), do: some_val(a, {:prod, @x, b})
  def collect(p), do: some_val(@top, {:meet, p, @x})
  def fiber(r, x), do: collect(inc({:prod, up(x), @x}, up(r)))
  def apply_to(f, x), do: collect(inc(up(f), {:arr, up(x), @x}))
  def mu(body), do: {:all, imp(inc(body, @x), @x)}
  def list_of(a), do: mu({:join, nil, {:prod, up(a), @x}})

  def scoped?({:var, i}, n), do: i < n
  def scoped?({:all, b}, n), do: scoped?(b, n + 1)
  def scoped?({:neg, a}, n), do: scoped?(a, n)
  def scoped?({k, a, b}, n) when k in @binary, do: scoped?(a, n) and scoped?(b, n)
  def scoped?(_, _), do: true

  def up(t), do: shift(t, 0)
  def under(t), do: shift(t, 1)
  def under_inst(t, x), do: subst(t, up(x), 1)
  defp shift({:var, i}, k) when i >= k, do: {:var, i + 1}
  defp shift({:all, b}, k), do: {:all, shift(b, k + 1)}
  defp shift({:neg, a}, k), do: {:neg, shift(a, k)}
  defp shift({op, a, b}, k) when op in @binary, do: {op, shift(a, k), shift(b, k)}
  defp shift(t, _), do: t

  # Simultaneously instantiate a schema. Indices below depth belong to
  # binders inside the schema and cannot refer to arguments.
  def bind(t, args), do: bind_at(t, args, 0)
  defp bind_at({:var, i}, args, k) when i >= k, do: Enum.at(args, i - k, :bot)
  defp bind_at({:all, b}, args, k), do: {:all, bind_at(b, Enum.map(args, &up/1), k + 1)}
  defp bind_at({:neg, a}, args, k), do: {:neg, bind_at(a, args, k)}

  defp bind_at({op, a, b}, args, k) when op in @binary,
    do: {op, bind_at(a, args, k), bind_at(b, args, k)}

  defp bind_at(t, _, _), do: t

  def inst(t, x), do: subst(t, x, 0)
  defp subst({:var, k}, x, k), do: x
  defp subst({:var, i}, _, k) when i > k, do: {:var, i - 1}
  defp subst({:all, b}, x, k), do: {:all, subst(b, up(x), k + 1)}
  defp subst({:neg, a}, x, k), do: {:neg, subst(a, x, k)}
  defp subst({op, a, b}, x, k) when op in @binary, do: {op, subst(a, x, k), subst(b, x, k)}
  defp subst(t, _, _), do: t

  def apart?(:bot, _), do: true
  def apart?(_, :bot), do: true
  def apart?({:atom, x}, {:atom, y}), do: x != y
  def apart?({:lam, x}, {:lam, y}), do: x != y
  def apart?({:prod, a, b}, {:prod, c, d}), do: apart?(a, c) or apart?(b, d)

  def apart?(a, b) do
    x = kind(a)
    y = kind(b)
    x != :unknown and y != :unknown and x != y
  end

  defp kind(nil), do: nil
  defp kind({k, _}) when k in [:atom, :lam], do: k
  defp kind({:prod, _, _}), do: :prod
  defp kind(_), do: :unknown

  def positive?(t), do: variance(t, 0, true)
  defp variance({:var, i}, k, p), do: i != k or p
  defp variance({:neg, a}, k, p), do: variance(a, k, not p)
  defp variance({:all, b}, k, p), do: variance(b, k + 1, p)
  defp variance({:arr, a, b}, k, p), do: variance(a, k, not p) and variance(b, k, p)
  defp variance({op, a, b}, k, p) when op in @binary, do: variance(a, k, p) and variance(b, k, p)
  defp variance(_, _, _), do: true

  def uniform?(:bot), do: true
  def uniform?({:arr, _, :bot}), do: true
  def uniform?({op, t}) when op in [:all, :neg], do: uniform?(t)
  def uniform?({op, a, b}) when op in [:meet, :join], do: uniform?(a) and uniform?(b)
  def uniform?(_), do: false

  def nf({:neg, t}) do
    case nf(t) do
      {:neg, a} -> a
      a -> {:neg, a}
    end
  end

  def nf({:join, a, b}) do
    case {nf(a), nf(b)} do
      {:bot, y} -> y
      {x, :bot} -> x
      {x, x} -> x
      {x, y} -> {:join, x, y}
    end
  end

  def nf({:meet, a, b}) do
    case {nf(a), nf(b)} do
      {@top, y} -> y
      {x, @top} -> x
      {x, x} -> x
      {:bot, _} -> :bot
      {_, :bot} -> :bot
      {x, y} -> {:meet, x, y}
    end
  end

  def nf({op, a, b}) when op in [:prod, :arr], do: {op, nf(a), nf(b)}
  def nf({:all, b}), do: {:all, nf(b)}
  def nf(t), do: t
end
