defmodule ProofSTT.Recursion do
  @moduledoc """
  Recursive first-order programs as types of pairs. Build a termination
  proof for calls on strict subvalues, or check an explicit proof on a
  chosen input type. An unfolding proof alone does not ensure termination.
  """
  import ProofSTT.Algebra
  alias ProofSTT.{Checker, Symbolic, Wire}

  @x {:var, 0}
  @top {:neg, :bot}
  @nonpair {:neg, {:prod, @top, @top}}
  @tree {:join, @nonpair, {:prod, @x, @x}}

  defp test(:any), do: top()
  defp test(nil), do: nil
  defp test({:atom, s}) when is_binary(s), do: {:atom, s}
  defp test({:pair, l, r}), do: {:prod, test(l), test(r)}
  defp test({:or, l, r}), do: {:join, test(l), test(r)}
  defp test({:neg, a}), do: {:neg, test(a)}

  defp path([], a), do: a
  defp path([:left | ds], a), do: {:join, @nonpair, {:prod, path(ds, a), top()}}
  defp path([:right | ds], a), do: {:join, @nonpair, {:prod, top(), path(ds, a)}}

  defp pre({:pure, _}), do: top()
  defp pre({:pair, a, b}), do: {:meet, pre(a), pre(b)}
  defp pre({:map, _, a}), do: pre(a)

  defp pre({:branch, t, a, b}) do
    guard = test(t)
    {:meet, imp(guard, pre(a)), imp({:neg, guard}, pre(b))}
  end

  defp pre({:down, ds}), do: path(ds, @x)
  defp pre({:jump, p}), do: collect(inc(fiber(Symbolic.compile(p), @x), {:var, 1}))

  defp row({:pure, p}), do: fiber(Symbolic.compile(p), @x)
  defp row({:pair, a, b}), do: {:prod, row(a), row(b)}
  defp row({:map, p, a}), do: some_val(row(a), fiber(Symbolic.compile(p), @x))

  defp row({:branch, t, a, b}) do
    g = inc(@x, test(t))
    {:join, {:meet, g, row(a)}, {:meet, {:neg, g}, row(b)}}
  end

  defp row({:down, ds}) do
    targets =
      Enum.reduce(ds, @x, fn
        :left, x -> Symbolic.first(x)
        :right, x -> Symbolic.second(x)
      end)

    {:join, some_val(targets, fiber({:var, 2}, @x)), {:meet, inc(targets, :bot), nil}}
  end

  defp row({:jump, p}), do: fiber({:var, 1}, fiber(Symbolic.compile(p), @x))

  def domain(plan), do: mu(pre(plan))
  def graph(plan), do: mu(sigma(top(), row(plan)))
  def trees, do: mu(@tree)

  defp export(a, b, steps) do
    json = Wire.encode_shared({a, b, List.flatten(steps)})
    if Checker.check(json) == :accepted, do: {:ok, json}, else: {:error, :replay_failed}
  end

  def unfolding(plan) do
    body = sigma(top(), row(plan))
    g = mu(body)
    step = inst(body, g)

    export(top(), eqv(g, step), [
      :both,
      {:reflect, g, step},
      {:unroll, body},
      :refl,
      {:reflect, step, g},
      {:fold, body},
      :refl
    ])
  end

  # Follow the same strengthened induction as Recursion/Structural.lean.
  def structural(plan) do
    body = pre(plan)
    strengthened = {:meet, @tree, body}

    all_safe =
      least(@tree, mu(strengthened), [
        {:fold, strengthened},
        :both,
        :refl,
        step(plan, strengthened)
      ])

    enough = least(strengthened, mu(body), [:right, {:fold, body}, :refl])
    export(trees(), mu(body), [{:trans, mu(strengthened)}, all_safe, enough])
  catch
    :requires_proof -> {:error, :requires_proof}
  end

  defp least(body, inv, proof) do
    [{:allL, inv}, :casesOf, :exclude, {:reflect, inst(body, inv), inv}, proof, :refl]
  end

  defp subtree([], _), do: :refl
  defp subtree(ds, s), do: [{:unroll, s}, :left, path_proof(ds, s)]
  defp greatest(a), do: [{:schema, @x, top(), [a]}, {:bool, 24}]

  defp path_proof([d | ds], s) do
    side = subtree(ds, s)
    other = greatest(mu(s))
    args = if d == :left, do: [side, other], else: [other, side]
    [:casesOf, :inl, :refl, :inr, :prod, args]
  end

  defp step({:pure, _}, s), do: greatest(inst(@tree, mu(s)))
  defp step({:map, _, a}, s), do: step(a, s)
  defp step({:pair, a, b}, s), do: [:both, step(a, s), step(b, s)]
  defp step({:branch, _, a, b}, s), do: [:both, :inr, step(a, s), :inr, step(b, s)]
  defp step({:down, [_ | _] = ds}, s), do: path_proof(ds, s)
  defp step(_, _), do: throw(:requires_proof)

  @doc "Check both the proof and its connection to the requested program and inputs."
  def verify(plan, inputs, json) do
    with {:ok, {^inputs, result, _}} <- Wire.decode(json),
         true <- result == domain(plan) do
      Checker.check(json)
    else
      :error -> :invalid
      _ -> :rejected
    end
  end
end
