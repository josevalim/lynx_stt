defmodule ProofSTT.Foundation.Program do
  @moduledoc """
  Generate native totality evidence for a pure unary fragment of
  quoted Elixir. Type suggestions and the parser are shared with the
  earlier experiment. The resulting proof is checked with no imports.
  """
  alias ProofSTT.{Annotation, Infer}
  alias ProofSTT.Foundation.{Plan, Search}
  import ProofSTT.Foundation.Types

  def infer(ast, opts) do
    with {:ok, count, ann, suggestion} <- Infer.candidate(ast, &{:list, &1}) do
      target = lower(suggestion, 0)
      {^target, {:ascribe, {:lam, a, p}, ^target}} = prepare(ann, [], 0)
      contract = Enum.reduce(1..count//1, target, fn _, t -> {:all, t} end)
      rules = List.duplicate({:bind, :allR}, count) ++ [{:call, {:program, a, p}}]
      {:lam, body} = Annotation.erase(ann)
      ^body = Plan.erase(p)

      with {:ok, json} <- Search.prove(lam(body), contract, Keyword.put(opts, :steps, rules)),
           do: {:ok, contract, json}
    end
  catch
    :unresolved -> {:error, :unresolved}
  end

  def verify(ast, target, opts) do
    with {:ok, {:lam, body}} <- Infer.erase(ast) do
      case infer(ast, opts) do
        {:ok, ^target, json} -> {:ok, json}
        _ -> Search.prove(lam(body), target, opts)
      end
    end
  end

  # Lower inferred shapes only. Every suggested arrow incurs an
  # obligation for successful termination, including nested arrows.
  defp lower({:arr, a, b}, n), do: total(lower(a, n), lower(b, n))
  defp lower({:list, a}, n), do: list_of(lower(a, n))
  defp lower({:var, i}, n), do: {:var, i + n}
  defp lower({:atom, s}, _), do: atom(s)
  defp lower(nil, _), do: truth()
  defp lower({op, a, b}, n) when op in [:prod, :join], do: {op, lower(a, n), lower(b, n)}
  defp lower(_, _), do: throw(:unresolved)

  defp shift(env), do: Enum.map(env, &up/1)

  defp prepare({:var, i} = v, env, _), do: {Enum.fetch!(env, i), v}
  defp prepare(nil, _, _), do: {truth(), nil}
  defp prepare({:atom, s} = v, _, _), do: {atom(s), v}

  defp prepare({:cons, h, t}, env, n) do
    {a, p} = prepare(h, env, n)
    {b, q} = prepare(t, env, n)
    {{:prod, a, b}, {:cons, p, q}}
  end

  defp prepare({:lam, input, body}, env, n) do
    a = lower(input, n)
    {b, p} = prepare(body, shift([a | env]), n + 1)
    # Suggested results have no dependence on the fresh runtime input.
    t = total(a, inst(b, top()))
    {t, {:ascribe, {:lam, a, {:ascribe, p, b}}, t}}
  end

  defp prepare({:app, f, x}, env, n) do
    case prepare(f, env, n) do
      {{:meet, {:arr, _, b}, _}, p} ->
        {_, q} = prepare(x, env, n)
        {b, {:app, p, q, b}}

      _ ->
        throw(:unresolved)
    end
  end

  defp prepare({:ifNil, t, y, z}, env, n) do
    {_, p} = prepare(t, env, n)
    {b, q} = prepare(y, env, n)
    {c, r} = prepare(z, env, n)
    {{:join, b, c}, {:ifNil, p, q, r}}
  end

  defp prepare({:recList, element, motive, z, s}, env, n) do
    a = lower(element, n)
    b = lower(motive, n)
    input = list_of(a)
    {_, p} = prepare(z, env, n)
    {_, q} = prepare(s, shift(shift([b, a, input | env])), n + 2)
    t = total(input, b)
    {t, {:ascribe, {:recList, a, up(b), p, q}, t}}
  end
end
