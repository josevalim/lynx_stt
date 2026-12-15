defmodule ProofSTT.Dependent do
  @moduledoc """
  Expansion of dependent terms and replay premises to ordinary type expressions.
  Type binders never extend the runtime closure environment.
  """
  import ProofSTT.Algebra

  def tuple(x, y), do: {:prod, x, {:prod, y, nil}}
  def sum(a, b), do: sigma(a, {:prod, b, nil})
  def typed(v, a), do: {:meet, single(v), inc(v, a)}
  def ident(a, b), do: {:meet, nil, eqv(a, b)}

  def fst(p), do: collect(some_val(top(), inc(tuple({:var, 1}, {:var, 0}), up(up(p)))))
  def snd(p), do: collect(some_val(top(), inc(tuple({:var, 0}, {:var, 1}), up(up(p)))))

  def call(f, x), do: some_val(f, some_val(up(x), apply_to({:var, 1}, {:var, 0})))

  def close([], e), do: {:lam, e}
  def close([x | xs], e), do: apply_to(close(xs, {:lam, e}), x)

  def named([]), do: top()
  def named([x | xs]), do: {:meet, single(x), named(xs)}

  @head {:recList, nil, {:var, 1}}
  @tail {:recList, nil, {:var, 2}}
  def erase({:pair, x, y}), do: {:cons, erase(x), {:cons, erase(y), nil}}
  def erase({:fst, p}), do: {:app, @head, erase(p)}
  def erase({:snd, p}), do: {:app, @head, {:app, @tail, erase(p)}}
  def erase({:app, f, x}), do: {:app, erase(f), erase(x)}
  def erase({:lam, b}), do: {:lam, erase(b)}
  def erase(t), do: t

  def out(ts, {:var, i}), do: Enum.at(ts, i, :bot)
  def out(ts, {:pair, x, y}), do: tuple(out(ts, x), out(ts, y))
  def out(ts, {:fst, p}), do: fst(out(ts, p))
  def out(ts, {:snd, p}), do: snd(out(ts, p))
  def out(ts, {:app, f, x}), do: call(out(ts, f), out(ts, x))
  def out(ts, {:lam, b}), do: close(ts, erase(b))
  def out(_, t), do: t

  # A fact is an implication. Replay checks its exact conclusion and
  # emits a new goal for its entire premise.
  def fact({:capture, env, body}), do: {single(close(env, body)), named(env)}

  def fact({:evaluate, env, body, x}) do
    y = out([x | env], body)
    {inc(close(env, erase(body)), {:arr, x, y}), {:meet, named([x | env]), single(y)}}
  end

  def fact({:invoke, f, x, a}) do
    {typed(call(f, x), a), {:meet, single(f), {:meet, single(x), inc(f, {:arr, x, a})}}}
  end

  def fact({:unpack, p, a, b}) do
    x = fst(p)
    y = snd(p)

    {{:meet, typed(x, a), {:meet, typed(y, inst(b, x)), eqv(p, tuple(x, y))}},
     typed(p, sum(a, b))}
  end
end
