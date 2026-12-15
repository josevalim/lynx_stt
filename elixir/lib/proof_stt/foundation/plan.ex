defmodule ProofSTT.Foundation.Plan do
  @moduledoc """
  Erase annotations to code and reconstruct the side conditions needed
  to prove totality. Program and type variables occupy different stacks.
  """
  import ProofSTT.Foundation.Types
  @x {:var, 0}

  def erase({:cons, x, y}), do: {:cons, erase(x), erase(y)}
  def erase({:lam, _, b}), do: {:lam, erase(b)}
  def erase({op, f, x, _}) when op in [:app, :applyDep], do: {:app, erase(f), erase(x)}
  def erase({:ifNil, t, y, n}), do: {:ifNil, erase(t), erase(y), erase(n)}
  def erase({:recList, _, _, z, s}), do: {:recList, erase(z), erase(s)}
  def erase({:ascribe, t, _}), do: erase(t)
  def erase(t), do: t

  def infer({:var, i}, g, ts) do
    case Enum.fetch(ts, i) do
      {:ok, a} -> {a, []}
      :error -> {:bot, [{g, truth(), :bot}]}
    end
  end

  def infer(nil, _, _), do: {truth(), []}
  def infer({:atom, a}, _, _), do: {atom(a), []}

  def infer({:cons, x, y}, g, ts) do
    {a, p} = infer(x, g, ts)
    {b, q} = infer(y, g, ts)
    {{:prod, a, b}, p ++ q}
  end

  def infer({:lam, a, t}, g, ts) do
    {b, p} = infer(t, extend(g, a), [@x | Enum.map(ts, &up/1)])
    {pi(a, b), p}
  end

  def infer({op, f, x, b}, g, ts) when op in [:app, :applyDep] do
    {c, p} = infer(f, g, ts)
    {a, q} = infer(x, g, ts)

    case op do
      :app -> {b, [{g, c, total(a, b)} | p ++ q]}
      :applyDep -> {inst(b, a), [{g, c, pi(a, b)}, {g, truth(), single(a)} | p ++ q]}
    end
  end

  def infer({:ifNil, t, y, n}, g, ts) do
    {a, p} = infer(t, g, ts)
    {b, q} = infer(y, [{a, truth()} | g], ts)
    {c, r} = infer(n, [{a, {:neg, truth()}} | g], ts)
    {{:join, b, c}, [{g, truth(), single(a)} | p ++ q ++ r]}
  end

  def infer({:recList, a, b, z, s}, g, ts) do
    {u, p} = infer(z, g, ts)
    ctx = g |> extend(list_of(a)) |> extend(up(a))
    env = [up(b), @x, {:var, 1} | Enum.map(ts, &up(up(&1)))]
    {v, q} = infer(s, ctx, env)
    {pi(list_of(a), b), [{g, u, inst(b, truth())}, {ctx, v, cons_at(b)} | p ++ q]}
  end

  def infer({:ascribe, t, a}, g, ts) do
    {b, p} = infer(t, g, ts)
    {a, [{g, b, a} | p]}
  end
end
