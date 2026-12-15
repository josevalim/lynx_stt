defmodule ProofSTT.Annotation do
  @moduledoc """
  Reconstruct a contract and its inclusion premises from a finite program
  annotation. Erasure is compared with the literal closure being certified.
  """
  import ProofSTT.Algebra, only: [list_of: 1]

  def erase({:lam, _, b}), do: {:lam, erase(b)}
  def erase({:cast, e, _}), do: erase(e)
  def erase({:recList, _, _, z, s}), do: {:recList, erase(z), erase(s)}
  def erase({:select, t, true, y, n}), do: {:ifNil, erase(t), erase(y), n}
  def erase({:select, t, false, n, y}), do: {:ifNil, erase(t), y, erase(n)}
  def erase({:ifNil, t, y, n}), do: {:ifNil, erase(t), erase(y), erase(n)}
  def erase({op, a, b}) when op in [:cons, :app], do: {op, erase(a), erase(b)}
  def erase(e), do: e

  def infer({:var, i}, env) do
    case Enum.fetch(env, i) do
      {:ok, t} -> {t, []}
      :error -> :fail
    end
  end

  def infer({:atom, _} = a, _), do: {a, []}
  def infer(nil, _), do: {nil, []}

  def infer({:cons, h, t}, env) do
    with {a, p} <- infer(h, env), {b, q} <- infer(t, env) do
      {{:prod, a, b}, p ++ q}
    end
  end

  def infer({:lam, a, body}, env) do
    with {b, p} <- infer(body, [a | env]), do: {{:arr, a, b}, p}
  end

  def infer({:app, f, x}, env) do
    with {{:arr, a, b}, p} <- infer(f, env), {c, q} <- infer(x, env) do
      {b, [{c, a} | p ++ q]}
    else
      _ -> :fail
    end
  end

  def infer({:ifNil, t, y, n}, env) do
    with {_, p} <- infer(t, env), {a, q} <- infer(y, env), {b, r} <- infer(n, env) do
      {{:join, a, b}, p ++ q ++ r}
    end
  end

  def infer({:select, t, c, e, _}, env) do
    with {a, p} <- infer(t, env), {b, q} <- infer(e, env) do
      {b, [{a, if(c, do: nil, else: {:neg, nil})} | p ++ q]}
    end
  end

  def infer({:recList, a, b, z, s}, env) do
    xs = list_of(a)

    with {u, p} <- infer(z, env), {v, q} <- infer(s, [b, a, xs | env]) do
      {{:arr, xs, b}, [{u, b}, {v, b} | p ++ q]}
    end
  end

  def infer({:cast, e, t}, env) do
    with {u, p} <- infer(e, env), do: {t, [{u, t} | p]}
  end
end
