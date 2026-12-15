defmodule ProofSTT.Infer do
  @moduledoc """
  Infer a polymorphic contract for a quoted, closed unary function.

  This is untrusted elaboration. The first pass collects constraints on
  lambda domains and fold types. The second pass checks the resulting
  annotations, producing a certificate for the *erased* machine program.
  No macro expansion or evaluation of user-supplied code takes place.
  """
  alias ProofSTT.{Algebra, Annotation, Search}

  # Both calculi share parsing and type suggestions. Each checker
  # independently validates the erasure and reconstructs its premises.
  @doc false
  def candidate(ast, list_of) do
    {:lam, _domain, _body} = term = function(ast)
    {t, subst} = synth(term, [], %{})
    refs = variables({t, term}, subst, []) |> Enum.uniq()
    slots = refs |> Enum.reverse() |> Enum.with_index() |> Map.new()
    ann = materialize(term, subst, slots, list_of)
    result = materialize(t, subst, slots, list_of)
    {:ok, length(refs), ann, result}
  catch
    {:inference, error} -> {:error, error}
  end

  @doc false
  def erase(ast) do
    {:ok, Annotation.erase(function(ast))}
  catch
    {:inference, error} -> {:error, error}
  end

  def infer(ast) do
    with {:ok, count, {:lam, a, body} = ann, result} <- candidate(ast, &Algebra.list_of/1) do
      rhs = Enum.reduce(1..count//1, result, fn _, r -> {:all, r} end)
      script = List.duplicate(:allR, count) ++ [{:program, a, body}]

      with {:ok, json} <- Search.finish(Annotation.erase(ann), rhs, script) do
        {:ok, rhs, json}
      end
    end
  end

  def verify(ast, target) do
    term = function(ast)
    {t, subst} = synth(term, [], %{})
    script = plan(target, {t, term, subst})
    Search.finish(Annotation.erase(term), target, script)
  catch
    {:inference, error} -> {:error, error}
  end

  # Each arm of an overloaded contract can choose independent annotations.
  # Their program erasures must be identical.
  defp plan({:all, b}, src), do: [:allR | plan(b, src)]
  defp plan({:join, {:neg, _}, b}, src), do: [:into, :left | plan(b, src)]
  defp plan({:meet, a, b}, src), do: [:both | plan(a, src) ++ plan(b, src)]

  defp plan({:arr, _, _} = shape, {t, term, subst}) do
    subst = constrain(t, shape, subst)
    {:lam, domain, body} = materialize(term, subst, %{}, &Algebra.list_of/1)
    body = specialize(body, [domain])

    case Annotation.infer(body, [domain]) do
      :fail -> fail(:bad_annotation)
      {_, ps} -> [{:program, domain, body} | List.duplicate(:auto, 1 + length(ps))]
    end
  end

  defp plan(_, _), do: fail(:expected_arrow)

  defp specialize({:lam, a, b}, env), do: {:lam, a, specialize(b, [a | env])}

  defp specialize({op, a, b}, env) when op in [:cons, :app],
    do: {op, specialize(a, env), specialize(b, env)}

  defp specialize({:ifNil, test, y, n}, env) do
    t = specialize(test, env)

    case Annotation.infer(t, env) do
      {nil, _} ->
        {:select, t, true, specialize(y, env), Annotation.erase(n)}

      {a, _} ->
        if a == {:neg, nil} or Algebra.apart?(a, nil) do
          {:select, t, false, specialize(n, env), Annotation.erase(y)}
        else
          {:ifNil, t, specialize(y, env), specialize(n, env)}
        end

      :fail ->
        fail(:bad_annotation)
    end
  end

  defp specialize(e, _), do: e

  defp fail(reason), do: throw({:inference, reason})
  defp fresh, do: {:meta, make_ref()}

  defp function({:fn, _, _} = ast), do: parse(ast, [])
  defp function(_), do: fail(:expected_function)

  defp key(name, metadata, context), do: {name, Keyword.get(metadata, :counter, context)}

  defp parse({:fn, _, [{:->, _, [[{x, m, c}], b]}]}, env)
       when is_atom(x) and is_list(m) and is_atom(c) do
    {:lam, fresh(), parse(b, [key(x, m, c) | env])}
  end

  defp parse({x, m, c}, env) when is_atom(x) and is_list(m) and is_atom(c) and x != :_ do
    case Enum.find_index(env, &(&1 == key(x, m, c))) do
      nil -> fail(:free_variable)
      i -> {:var, i}
    end
  end

  defp parse(x, _) when is_atom(x), do: {:atom, Atom.to_string(x)}
  defp parse([], _), do: nil
  defp parse([{:|, _, [x, xs]}], env), do: {:cons, parse(x, env), parse(xs, env)}
  defp parse([x | xs], env), do: {:cons, parse(x, env), parse(xs, env)}

  defp parse({{:., _, [f]}, _, [x]}, env), do: {:app, parse(f, env), parse(x, env)}

  defp parse({:if, _, [{op, _, [x, []]}, [do: a, else: b]]}, env) when op in [:==, :===] do
    {:ifNil, parse(x, env), parse(a, env), parse(b, env)}
  end

  defp parse({{:., _, [mod, :map]}, _, [xs, f]}, env) do
    case mod do
      Enum ->
        :ok

      {:__aliases__, meta, [:Enum]} ->
        unless Keyword.get(meta, :alias, false) in [false, Enum], do: fail(:unsupported)

      _ ->
        fail(:unsupported)
    end

    # Bind xs and f once, in source order. The step sees the recursive
    # result, head, tail, f and original input, in that order.
    a = fresh()
    b = fresh()
    step = {:cons, {:app, {:var, 3}, {:var, 1}}, {:var, 0}}
    fold = {:recList, a, {:list, b}, nil, step}
    mapper = {:lam, {:list, a}, {:lam, {:arr, a, b}, {:app, fold, {:var, 1}}}}
    {:app, {:app, mapper, parse(xs, env)}, parse(f, env)}
  end

  defp parse(_, _), do: fail(:unsupported)

  defp synth(nil, _, s), do: {nil, s}
  defp synth({:atom, _} = a, _, s), do: {a, s}
  defp synth({:var, i}, env, s), do: {Enum.fetch!(env, i), s}

  defp synth({:lam, a, body}, env, s) do
    {b, s} = synth(body, [a | env], s)
    {{:arr, a, b}, s}
  end

  defp synth({:cons, h, t}, env, s) do
    {a, s} = synth(h, env, s)
    {b, s} = synth(t, env, s)
    {{:prod, a, b}, s}
  end

  defp synth({:app, f, arg}, env, s) do
    {t, s} = synth(f, env, s)
    {a, s} = synth(arg, env, s)

    case resolve(t, s) do
      {:arr, x, b} ->
        {b, constrain(a, x, s)}

      {:meta, id} ->
        b = fresh()
        {b, assign(id, {:arr, a, b}, s)}

      _ ->
        fail(:expected_arrow)
    end
  end

  defp synth({:ifNil, t, y, n}, env, s) do
    {_, s} = synth(t, env, s)
    {a, s} = synth(y, env, s)
    {b, s} = synth(n, env, s)
    {{:join, a, b}, s}
  end

  # Only the fixed, generated map pattern creates this form. Its base and
  # step have ordinary inclusion premises on replay.
  defp synth({:recList, a, b, _, _}, _, s), do: {{:arr, {:list, a}, b}, s}

  defp resolve({:meta, id} = t, s) do
    case Map.fetch(s, id) do
      {:ok, next} -> resolve(next, s)
      :error -> t
    end
  end

  defp resolve(t, _), do: t

  defp assign(id, t, s) do
    if id in variables(t, s, []), do: fail(:infinite_type)
    Map.put(s, id, t)
  end

  # Equalities are hints for choosing types. Rigid mismatches remain
  # subtyping obligations. A failed search never produces a certificate.
  defp constrain(left, right, s) do
    case {resolve(left, s), resolve(right, s)} do
      {t, t} ->
        s

      {{:meta, id}, t} ->
        assign(id, t, s)

      {t, {:meta, id}} ->
        assign(id, t, s)

      {{op, a, b}, {op, c, d}} when op in [:arr, :prod, :join] ->
        constrain(b, d, constrain(a, c, s))

      {{:list, a}, {:list, b}} ->
        constrain(a, b, s)

      {{:prod, a, b}, {:list, c}} ->
        constrain(b, {:list, c}, constrain(a, c, s))

      _ ->
        s
    end
  end

  defp variables(t, s, acc) do
    case resolve(t, s) do
      {:meta, id} ->
        [id | acc]

      node when is_tuple(node) ->
        node |> Tuple.to_list() |> Enum.reverse() |> Enum.reduce(acc, &variables(&1, s, &2))

      _ ->
        acc
    end
  end

  defp materialize(t, s, slots, list_of) do
    case resolve(t, s) do
      {:meta, id} ->
        case Map.fetch(slots, id) do
          {:ok, i} -> {:var, i}
          :error -> Algebra.top()
        end

      {:list, a} ->
        list_of.(materialize(a, s, slots, list_of))

      node when is_tuple(node) ->
        node
        |> Tuple.to_list()
        |> Enum.map(&materialize(&1, s, slots, list_of))
        |> List.to_tuple()

      leaf ->
        leaf
    end
  end
end
