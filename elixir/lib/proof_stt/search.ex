defmodule ProofSTT.Search do
  @moduledoc """
  Bounded, untrusted proof search. Every returned instruction stream goes
  back through the ordinary JSON checker. Failure means the goal is open.
  """
  alias ProofSTT.{Checker, Wire}
  import ProofSTT.Algebra

  def prove(a, b, depth \\ 36, nodes \\ 1024)
      when is_integer(depth) and depth >= 0 and is_integer(nodes) and nodes >= 0 do
    finish(a, b, [], depth, nodes)
  end

  @doc "Apply a script, expanding :auto goals and solving any remaining premises."
  def finish(a, b, prefix, depth \\ 36, nodes \\ 1024)
      when is_integer(depth) and depth >= 0 and is_integer(nodes) and nodes >= 0 do
    run(a, b, prefix, depth, nodes, &Wire.encode/1)
  end

  @doc "Like finish/3, using a shared type table for larger scripts."
  def finish_shared(a, b, prefix), do: run(a, b, prefix, 36, 1024, &Wire.encode_shared/1)

  defp run(a, b, prefix, depth, nodes, encode) do
    if scoped?(a, 0) and scoped?(b, 0) do
      # Search may backtrack. This budget is private to one call and is
      # shared by all attempted branches, including discarded ones.
      remaining = :counters.new(1, [])
      :counters.put(remaining, 1, nodes)

      case start(prefix, [{[], a, b}], depth, {MapSet.new(), remaining}) do
        nil ->
          {:error, :unsolved}

        rs ->
          json = encode.({a, b, rs})

          case Checker.check(json) do
            :accepted -> {:ok, json}
            _ -> {:error, :replay_failed}
          end
      end
    else
      {:error, :unbound_variable}
    end
  catch
    :search_limit -> {:error, :search_limit}
  end

  defp start([], gs, depth, budget), do: solve_each(gs, depth, budget)
  defp start([_ | _], [], _, _), do: nil

  defp start([:auto | rs], [g | gs], depth, budget) do
    with p when is_list(p) <- solve(g, depth, budget),
         q when is_list(q) <- start(rs, gs, depth, budget),
         do: p ++ q
  end

  defp start([r | rs], [g | gs], depth, budget) do
    case Checker.premises(r, g) do
      :fail -> nil
      ps -> if rest = start(rs, ps ++ gs, depth, budget), do: [r | rest]
    end
  end

  defp solve(_, 0, _), do: nil

  defp solve({ctx, a, b} = g, n, {visited, remaining}) do
    :counters.sub(remaining, 1, 1)
    if :counters.get(remaining, 1) < 0, do: throw(:search_limit)

    unless MapSet.member?(visited, g) do
      seen = {MapSet.put(visited, g), remaining}
      assumption = Enum.find_index(ctx, &(&1 == {a, b}))

      cond do
        a == b ->
          [:refl]

        assumption != nil ->
          [{:hyp, assumption}]

        nf(a) == nf(b) ->
          [:conv]

        Checker.premises({:bool, 40}, g) == [] ->
          [{:bool, 40}]

        ctx != [] and Checker.premises({:bool, 48}, {ctx, top(), inc(a, b)}) == [] ->
          [:read, {:bool, 48}]

        true ->
          Enum.find_value(candidates(a, b), fn
            {:least, body} ->
              # Introduce the invariant and use the defining intersection.
              step = inst(body, b)

              if proof = solve({ctx, step, b}, n - 1, seen) do
                [{:allL, b}, :casesOf, :exclude, {:reflect, step, b}] ++ proof ++ [:refl]
              end

            r ->
              case Checker.premises(r, g) do
                :fail -> nil
                gs -> if sub = solve_each(gs, n - 1, seen), do: [r | sub]
              end
          end)
      end
    end
  end

  defp solve_each([], _, _), do: []

  defp solve_each([g | gs], n, seen) do
    with p when is_list(p) <- solve(g, n, seen),
         q when is_list(q) <- solve_each(gs, n, seen) do
      p ++ q
    end
  end

  defp recursive({:all, {:join, {:neg, {:arr, {:meet, t, {:neg, {:var, 0}}}, :bot}}, {:var, 0}}}),
    do: {:ok, t}

  defp recursive(_), do: :none

  defp candidates(a, b) do
    # Prefer leastness before unfolding, before trying a Boolean projection.
    left =
      case recursive(a) do
        {:ok, t} -> [{:least, t}, {:unroll, t}]
        _ -> []
      end

    right =
      case recursive(b) do
        {:ok, t} -> [{:fold, t}]
        _ -> []
      end

    leaves =
      case b do
        {:arr, {:meet, l, {:neg, r}}, :bot} ->
          [{:reflect, l, r}]

        {:meet, {:neg, {:arr, {:meet, x, {:neg, :bot}}, :bot}}, _} ->
          case x do
            {:prod, u, v} -> [{:literal, x}, {:paired, u, v}]
            _ -> [{:literal, x}]
          end

        _ ->
          []
      end

    left ++
      right ++
      leaves ++
      [
        :apart,
        {:prodApart, true},
        {:prodApart, false},
        :intro,
        :into,
        :both,
        :casesOf,
        :prod,
        :arr,
        :overlap,
        :partition,
        :identity,
        {:compute, 32},
        :neg,
        :allR,
        :exL,
        :distribute,
        :inl,
        :inr,
        :left,
        :right,
        :exclude
      ]
  end
end
