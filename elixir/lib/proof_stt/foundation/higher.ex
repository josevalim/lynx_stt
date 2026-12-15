defmodule ProofSTT.Foundation.Higher do
  @moduledoc """
  Typed syntax for finite-type arithmetic. A binder calls its builder
  once, with a fresh name. Compilation rejects escaped names and checks
  sorts before producing a finite ranked type expression.

  `compile/1` returns the sort and singleton-valued expression of a term.
  `statement/1` returns the subset of truth for a proposition. A proof
  still needs a stream of inclusion steps accepted by Levels.
  """

  alias ProofSTT.Foundation.Ranked, as: R
  alias ProofSTT.Foundation.Calculation

  @x {:var, 0}
  @no {:lit, {:atom, "false"}}
  @layer {:join, {:lit, nil}, {:iUnion, 0, @x, {:prod, {:lit, nil}, @x}}}
  @param {:thenDo, :second, {:thenDo, :second, :first}}
  @ih {:thenDo, :second, {:thenDo, :second, :second}}
  @add {:fold, :second, {:pair, :first, @ih}}
  @mul {:fold, nil, {:thenDo, {:pair, @param, @ih}, @add}}

  def arrow(a, b), do: {:fn, a, b}
  def primitive(:plus), do: @add
  def primitive(:times), do: @mul
  def predicate, do: arrow(:num, :prop)
  def nat_layer, do: @layer

  def level(a) when a in [:num, :prop], do: 0
  def level({:fn, a, b}), do: max(level(a), level(b)) + 1
  def level(_), do: raise(ArgumentError, "unknown sort")

  def carrier(:num), do: R.mu(0, @layer)
  def carrier(:prop), do: {:join, R.truth(), @no}
  def carrier({:fn, a, b}), do: R.mixed_pi(level(a), level(b), carrier(a), R.up(carrier(b)))

  def num(n) when is_integer(n) and n >= 0, do: {:num, n}
  def succ(x), do: {:succ, x}
  def plus(x, y), do: {:plus, x, y}
  def times(x, y), do: {:times, x, y}
  def absurd, do: :absurd
  def implies(p, q), do: {:implies, p, q}
  def equal(x, y), do: {:equal, x, y}
  def app(f, x), do: {:app, f, x}
  def lam(a, body), do: binder(:lam, a, body)
  def forall(a, body), do: binder(:every, a, body)

  defp binder(k, sort, body) when is_function(body, 1) do
    _ = level(sort)
    id = make_ref()
    {k, sort, id, body.({:name, id})}
  end

  defp numeral(0), do: nil
  defp numeral(n), do: {:cons, nil, numeral(n - 1)}

  defp bit(p), do: {:join, R.select(p, R.truth()), R.select(R.not_p(p), @no)}
  defp read(t), do: R.inc(0, t, R.truth())

  defp require_sort({s, t}, s), do: t

  defp require_sort({got, _}, s) do
    raise ArgumentError, "expected #{inspect(s)}, got #{inspect(got)}"
  end

  defp check(t, env, s), do: require_sort(term(t, env), s)

  defp term({:name, id}, env) do
    case Enum.find_index(env, fn {key, _} -> key == id end) do
      nil -> raise ArgumentError, "a bound variable escaped its scope"
      n -> {elem(Enum.at(env, n), 1), {:var, n}}
    end
  end

  defp term({:num, n}, _) when is_integer(n) and n >= 0, do: {:num, {:lit, numeral(n)}}
  defp term({:succ, x}, env), do: {:num, {:prod, R.truth(), check(x, env, :num)}}

  defp term({op, x, y}, env) when op in [:plus, :times] do
    xy = {:prod, check(x, env, :num), check(y, env, :num)}
    code = primitive(op)
    {:num, Calculation.apply_program(code, xy)}
  end

  defp term({:lam, a, id, body}, env) do
    {b, t} = term(body, [{id, a} | env])
    {arrow(a, b), R.lambda(level(a), level(b), carrier(a), t)}
  end

  defp term({:app, f, x}, env) do
    case term(f, env) do
      {{:fn, a, b}, g} -> {b, R.app(level(a), level(b), g, check(x, env, a))}
      _ -> raise ArgumentError, "application requires a function"
    end
  end

  defp term(:absurd, _), do: {:prop, @no}

  defp term({:implies, p, q}, env) do
    {:prop, bit(R.imp(read(check(p, env, :prop)), read(check(q, env, :prop))))}
  end

  defp term({:equal, _, _} = e, env), do: {:prop, bit(claim(e, env))}

  defp term({:every, a, id, p}, env) do
    body = check(p, [{id, a} | env], :prop)
    {:prop, bit(R.every(level(a), carrier(a), read(body)))}
  end

  defp term(_, _), do: raise(ArgumentError, "invalid expression")

  defp claim(:absurd, _), do: :bot
  defp claim({:implies, p, q}, env), do: R.imp(claim(p, env), claim(q, env))

  defp claim({:equal, x, y}, env) do
    {s, t} = term(x, env)
    R.eqv(level(s), t, check(y, env, s))
  end

  defp claim({:every, a, id, p}, env),
    do: R.every(level(a), carrier(a), claim(p, [{id, a} | env]))

  defp claim(t, env), do: read(check(t, env, :prop))

  def compile(t), do: term(t, [])
  def statement(p), do: claim(p, [])

  def induction_law do
    forall(predicate(), fn p ->
      step = forall(:num, fn n -> implies(app(p, n), app(p, succ(n))) end)
      implies(app(p, num(0)), implies(step, forall(:num, fn n -> app(p, n) end)))
    end)
  end

  def leibniz(a) do
    forall(a, fn x ->
      forall(a, fn y ->
        forall(arrow(a, :prop), fn p ->
          implies(equal(x, y), implies(app(p, x), app(p, y)))
        end)
      end)
    end)
  end
end
