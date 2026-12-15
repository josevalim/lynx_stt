defmodule ProofSTT.Foundation.Search do
  @moduledoc """
  Bounded, untrusted elaboration. Candidates expand to ordinary kernel
  steps, with :auto marking missing subproofs. All branches share a node
  budget. The checker replays the final JSON from scratch.
  """
  alias ProofSTT.Foundation.Checker
  alias ProofSTT.Wire
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive
  @one {:lit, nil}
  @x {:var, 0}
  @fun {:arr, :bot, :bot}

  def prove(a, b, opts) do
    depth = Keyword.get(opts, :depth, 40)
    nodes = Keyword.get(opts, :nodes, 2048)
    steps = List.flatten(Keyword.get(opts, :steps, []))

    unless is_integer(depth) and depth >= 0 and is_integer(nodes) and nodes >= 0,
      do: raise(ArgumentError, "expected nonnegative depth and nodes")

    if scoped?(a, 0) and scoped?(b, 0) do
      budget = :counters.new(1, [])
      :counters.put(budget, 1, nodes)

      case run(steps, [{[], a, b}], {depth, MapSet.new(), budget}) do
        nil ->
          {:error, :unsolved}

        proof ->
          json = Wire.encode_foundation(bundle(a, b, proof))
          if Checker.check(json) == :accepted, do: {:ok, json}, else: {:error, :replay_failed}
      end
    else
      {:error, :unbound_variable}
    end
  catch
    :search_limit -> {:error, :search_limit}
  end

  defp run([], [], _), do: []
  defp run([_ | _], [], _), do: nil
  defp run([], [_ | _] = goals, state), do: run([:auto], goals, state)

  defp run([:auto | rs], [g | gs], state) do
    with p when is_list(p) <- solve(g, state), q when is_list(q) <- run(rs, gs, state), do: p ++ q
  end

  defp run([rule | rs], [g | gs], state) do
    case Checker.premises(rule, g) do
      :fail -> nil
      ps -> if rest = run(rs, ps ++ gs, state), do: [rule | rest]
    end
  end

  defp solve(_, {0, _, _}), do: nil

  defp solve({ctx, a, b} = goal, {n, seen, budget}) do
    :counters.sub(budget, 1, 1)
    if :counters.get(budget, 1) < 0, do: throw(:search_limit)

    unless MapSet.member?(seen, goal) do
      next = {n - 1, MapSet.put(seen, goal), budget}

      cond do
        a == b ->
          [refl()]

        b == top() ->
          [{:order, :top}]

        a == :bot ->
          [{:order, :bot}]

        i = Enum.find_index(ctx, &(&1 == {a, b})) ->
          [hyp(i)]

        Checker.premises({:order, {:bool, 64}}, goal) == [] ->
          [{:order, {:bool, 64}}]

        i = Enum.find_index(ctx, &(&1 == {truth(), inc(a, b)})) ->
          List.flatten([read(a, b, hyp(i))])

        true ->
          Enum.find_value(candidates(ctx, a, b), fn plan ->
            run(List.flatten([plan]), [goal], next)
          end)
      end
    end
  end

  defp inclusion({:meet, @one, {:neg, {:iUnion, {:meet, a, {:neg, b}}, @one}}}), do: {a, b}
  defp inclusion(_), do: nil

  defp total_parts({:meet, {:arr, a, b}, {:neg, {:iUnion, a, {:arr, @x, :bot}}}}), do: {a, b}
  defp total_parts(_), do: nil

  defp mu_body({:all, {:join, {:neg, {:iUnion, guard, {:neg, :bot}}}, @x}}) do
    case inclusion(guard) do
      {t, @x} -> if positive?(t), do: t
      _ -> nil
    end
  end

  defp mu_body(_), do: nil

  defp candidates(ctx, a, b) do
    left = mu_body(a)
    right = mu_body(b)

    induction =
      cond do
        left && right -> [least(left, b, trans(inst(right, b), :auto, fold(right)))]
        left -> [least(left, b, :auto)]
        true -> []
      end

    folding = if right, do: [trans(inst(right, b), :auto, fold(right))], else: []

    logic(a, b) ++
      functions(a, b) ++
      bounds(ctx, a) ++
      induction ++
      folding ++
      structural(a, b) ++ witnesses(ctx, a, b)
  end

  defp logic(@one, {:join, {:meet, @one, {:neg, p}}, _}) do
    case inclusion(p) do
      {x, y} -> [assume_inc(x, y, :auto)]
      _ -> [implication(p, :auto)]
    end
  end

  defp logic(@one, b) do
    case inclusion(b) do
      {x, y} -> observed(x, y) ++ [reflect(x, y, :auto)]
      nil -> singleton(b) ++ failed(b)
    end
  end

  defp logic(_, _), do: []

  defp observed({:lit, f}, t) do
    case total_parts(t) do
      {{:lit, x}, {:lit, y}} -> [{:call, {:observe, 32, f, x, {:ok, y}}}]
      _ -> []
    end
  end

  defp observed(_, _), do: []

  defp failed({:meet, @one, {:neg, t}}) do
    case inclusion(t) do
      {{:lit, f}, {:arr, {:lit, x}, {:neg, :bot}}} -> [{:call, {:observe, 32, f, x, :error}}]
      _ -> []
    end
  end

  defp failed(_), do: []

  defp singleton({:iUnion, {:lit, v}, _}), do: [literal(v)]
  defp singleton({:iUnion, {:prod, x, y}, _}), do: [{:order, {:paired, x, y}}]
  defp singleton(_), do: []

  defp bounds(ctx, {:var, _} = x) do
    for {{^x, t}, i} <- Enum.with_index(ctx), do: trans(t, hyp(i), :auto)
  end

  defp bounds(_, _), do: []

  defp functions({:meet, @fun, {:neg, {:iUnion, a, {:neg, t}}}}, target) do
    with {@x, body} <- total_parts(t),
         {^a, b} <- total_parts(target),
         true <- body == up(b) do
      [pi_total(a, b)]
    else
      _ -> []
    end
  end

  defp functions({:lit, {:closure, e, _}}, {:meet, @fun, {:neg, {:iUnion, a, {:neg, t}}}}) do
    case total_parts(t) do
      {@x, b} ->
        case annotate(e, b) do
          :unknown -> []
          p -> [{:call, {:program, a, p}}]
        end

      _ ->
        []
    end
  end

  defp functions({:lit, {:closure, e, _}}, {:arr, _, b}) do
    direct = if e == @x, do: [{:call, :identity}], else: []

    case partial(e, up(b)) do
      :unknown -> direct
      p -> direct ++ [{:call, {:safety, p}}]
    end
  end

  defp functions({:lit, {:closure, _, _}}, target) do
    case total_parts(target) do
      {a, b} -> [trans(pi(a, up(b)), :auto, pi_total(a, b))]
      _ -> []
    end
  end

  defp functions(_, _), do: []

  defp partial({:cons, h, t}, _) do
    with a when a != :unknown <- partial(h, top()),
         b when b != :unknown <- partial(t, top()),
         do: {:cons, a, b}
  end

  defp partial({:app, f, x}, b) do
    with p when p != :unknown <- partial(f, top()),
         q when q != :unknown <- partial(x, top()),
         do: {:app, p, q, b}
  end

  defp partial({:ifNil, t, y, n}, b) do
    with p when p != :unknown <- partial(t, top()),
         q when q != :unknown <- partial(y, b),
         r when r != :unknown <- partial(n, b),
         do: {:ifNil, p, q, r}
  end

  defp partial(e, b) do
    case annotate(e, b) do
      :unknown -> :unknown
      p -> {:proven, p}
    end
  end

  defp annotate({:var, _} = v, _), do: v
  defp annotate({:atom, _} = v, _), do: v
  defp annotate(nil, _), do: nil

  defp annotate({:cons, h, t}, _) do
    with a when a != :unknown <- annotate(h, top()),
         b when b != :unknown <- annotate(t, top()),
         do: {:cons, a, b}
  end

  defp annotate({:ifNil, t, y, n}, b) do
    with v when v != :unknown <- annotate(t, top()),
         a when a != :unknown <- annotate(y, b),
         c when c != :unknown <- annotate(n, b),
         do: {:ifNil, v, a, c}
  end

  defp annotate({:app, f, x}, b) do
    with a when a != :unknown <- annotate(f, top()),
         t when t != :unknown <- annotate(x, top()),
         do: {:app, a, t, b}
  end

  defp annotate(_, _), do: :unknown

  defp structural(a, b) do
    # Leave unrelated atoms opaque. Only applicable rules generate premises.
    primary = [
      {:order, :apart},
      {:order, {:prodApart, true}},
      {:order, {:prodApart, false}},
      {:order, :pairL},
      {:order, :pairR},
      {:order, :prod},
      {:call, :kind},
      {:call, :arr},
      {:call, :partition},
      {:call, :overlap},
      {:order, :both},
      {:order, :casesOf},
      {:order, :neg}
    ]

    binders =
      case {a, b} do
        {{:iUnion, _, _}, {:iUnion, _, _}} -> [{:bind, :unionMono}]
        {_, {:all, _}} -> [{:bind, :allR}]
        {_, {:neg, {:iUnion, _, {:neg, _}}}} -> [{:bind, :interR}]
        _ -> []
      end

    binders ++ primary ++ [{:order, :inl}, {:order, :inr}, {:order, :left}, {:order, :right}]
  end

  defp witnesses(ctx, a, {:iUnion, d, _}) do
    values = for {@one, {:iUnion, x, b}} <- ctx, single(x) == {:iUnion, x, b}, do: x

    possible =
      case a do
        {:prod, x, _} -> [x]
        _ -> []
      end

    from_domain =
      case d do
        {:meet, x, y} -> [x, y]
        _ -> []
      end

    (possible ++ from_domain ++ values ++ [a, d, @one])
    |> Enum.uniq()
    |> Enum.filter(fn x ->
      match?({:lit, _}, x) or match?({:prod, _, _}, x) or x in values
    end)
    |> Enum.map(fn x -> {:bind, {:unionR, x}} end)
  end

  defp witnesses(_, {:iUnion, _, _}, _), do: [{:bind, :unionL}]
  defp witnesses(_, _, _), do: []
end
