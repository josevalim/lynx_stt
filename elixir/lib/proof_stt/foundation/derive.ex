defmodule ProofSTT.Foundation.Derive do
  @moduledoc """
  Construct explicit prefix proofs. These generators are outside the
  trusted checker. In particular folding, unfolding, and leastness expand
  to ordinary subtyping steps on the quantified expression.
  """
  alias ProofSTT.{Machine, Wire}
  alias ProofSTT.Foundation.{Checker, Cycle, Plan, Safety}
  import ProofSTT.Foundation.Types
  @x {:var, 0}

  def bundle(a, b, steps, prior \\ []), do: {prior, {a, b, List.flatten(steps)}}

  def export(bundle) do
    text = Wire.encode_foundation(bundle)
    :accepted = Checker.check(text)
    text
  end

  def observe(f, x, fuel) do
    case Machine.run(fuel, {:call, f, x}) do
      :timeout ->
        :timeout

      outcome ->
        claim =
          case outcome do
            {:ok, y} -> returns({:lit, f}, {:lit, x}, {:lit, y})
            :error -> fails_at({:lit, f}, {:lit, x})
          end

        {:ok, bundle(truth(), claim, [{:call, {:observe, fuel, f, x, outcome}}])}
    end
  end

  def cycle(f, x, fuel, start, period) do
    if Cycle.valid?({:call, f, x}, fuel, start, period) do
      {:ok,
       bundle(truth(), diverges_at({:lit, f}, {:lit, x}), [
         {:call, {:cycle, fuel, start, period, f, x}}
       ])}
    else
      :error
    end
  end

  def program(a, body, env, goals) do
    {b, _} = Plan.infer(body, extend([], a), [@x | Enum.map(env, &{:lit, &1})])
    bundle(lam(Plan.erase(body), env), pi(a, b), [{:call, {:program, a, body}}, refl(), goals])
  end

  def safety(a, b, body, env, goals) do
    bundle(lam(Safety.erase(body), env), {:arr, a, b}, [{:call, {:safety, body}}, goals])
  end

  def refl, do: {:order, :refl}
  def hyp(i), do: {:order, {:hyp, i}}
  def trans(x, p, q), do: [{:order, {:trans, x}}, p, q]
  def cut(x, y, p, q), do: [{:order, {:cut, x, y}}, p, q]
  def left(p), do: [{:order, :left}, p]
  def right(p), do: [{:order, :right}, p]
  def inl(p), do: [{:order, :inl}, p]
  def inr(p), do: [{:order, :inr}, p]
  def both(p, q), do: [{:order, :both}, p, q]
  def literal(v), do: {:order, {:literal, v}}
  def union(x, s, m, p), do: [{:bind, {:unionR, x}}, s, m, p]

  def contradict(t, l, r) do
    trans(diff(t, t), both(l, r), [
      {:order, {:schema, diff(@x, @x), :bot, [t]}},
      {:order, {:bool, 8}}
    ])
  end

  def empty_union(a, absurd) do
    cut(a, :bot, absurd, [
      {:bind, :unionL},
      {:order, {:empty, @x}},
      hyp(0),
      trans(up(a), hyp(1), hyp(2))
    ])
  end

  def reflect(x, y, proof) do
    absurd = contradict(y, left(proof), right(refl()))

    both(refl(), [
      {:order, :disjoint},
      trans(:bot, empty_union(diff(x, y), absurd), {:order, :bot})
    ])
  end

  def read(x, y, proof) do
    c = squash(diff(x, y))

    bad =
      contradict(
        up(c),
        union(@x, hyp(0), hyp(1), refl()),
        trans(up(inc(x, y)), hyp(2), right(refl()))
      )

    cut(truth(), inc(x, y), proof, [
      {:order, {:split, x, y}},
      hyp(0),
      {:order, {:empty, truth()}},
      literal(nil),
      bad
    ])
  end

  def implication(p, yes) do
    # In the negative branch a fresh witness of truth \\ p is [].
    z = up(diff(truth(), p))
    eq = [{:order, :unique}, literal(nil), hyp(0), trans(z, hyp(1), left(refl()))]
    no = inl(trans(@x, eq, hyp(1)))
    [{:order, {:split, truth(), p}}, inr(yes), no]
  end

  def assume_inc(x, y, yes) do
    inh = union(@x, hyp(0), hyp(1), refl())
    bad = contradict(up(squash(diff(x, y))), left(inh), right(refl()))
    no = inl(both(refl(), [{:order, :disjoint}, trans(:bot, bad, {:order, :bot})]))
    [{:order, {:split, x, y}}, inr(yes), no]
  end

  def pi_total(_a, b) do
    t = total(@x, up(b))
    at_x = [{:order, :right}, {:bind, {:interL, @x}}, hyp(0), hyp(1), refl()]
    ordinary = [{:call, :each}, left(refl()), trans(t, at_x, left(refl()))]
    indexed = {:iUnion, @x, {:arr, @x, :bot}}

    no = [
      {:order, :disjoint},
      {:bind, :unionL},
      trans(indexed, union(@x, hyp(0), refl(), refl()), [
        {:order, :disjoint},
        trans(t, at_x, right(refl()))
      ])
    ]

    both(ordinary, no)
  end

  def least(t, inv, step) do
    premise = reflect(inst(t, inv), inv, step)

    [
      {:bind, {:allL, inv}},
      {:order, :casesOf},
      {:order, :exclude},
      union(truth(), literal(nil), premise, refl()),
      refl()
    ]
  end

  defp variance({:var, i}, i, k), do: hyp(k)
  defp variance({:neg, a}, i, k), do: [{:order, :neg}, variance(a, i, k)]

  defp variance({:join, a, b}, i, k),
    do: [{:order, :casesOf}, inl(variance(a, i, k)), inr(variance(b, i, k))]

  defp variance({:meet, a, b}, i, k), do: both(left(variance(a, i, k)), right(variance(b, i, k)))
  defp variance({:prod, a, b}, i, k), do: [{:order, :prod}, variance(a, i, k), variance(b, i, k)]
  defp variance({:arr, a, b}, i, k), do: [{:call, :arr}, variance(a, i, k), variance(b, i, k)]

  defp variance({:all, b}, i, k),
    do: [{:bind, :allR}, {:bind, {:allL, @x}}, variance(b, i + 1, k)]

  defp variance({:iUnion, a, b}, i, k),
    do: [{:bind, :unionMono}, variance(a, i, k), variance(b, i + 1, k + 2)]

  defp variance(_, _, _), do: refl()

  def mono(t, x, y, proof) do
    if !positive?(t), do: raise(ArgumentError, "mixed variance requires a monotonicity proof")
    cut(x, y, proof, variance(t, 0, 0))
  end

  def fold(t) do
    small = least(under(t), @x, hyp(0))
    image = mono(under(t), up(mu(t)), @x, small)
    yes = inr(trans(t, image, hyp(0)))
    inhab = union(@x, hyp(0), hyp(1), refl())
    bad = contradict(up(squash(diff(t, @x))), left(inhab), right(refl()))
    no = inl([{:order, :disjoint}, trans(:bot, empty_union(up(inc(t, @x)), bad), {:order, :bot})])
    [{:bind, :allR}, {:order, {:split, t, @x}}, yes, no]
  end

  def unroll(t) do
    step = inst(t, mu(t))
    least(t, step, mono(t, step, mu(t), fold(t)))
  end

  @doc "Supply the entire obligation inv ⊆ t(inv) as the witness for ν."
  def coinduct(t, inv, step) do
    premise = reflect(inv, inst(t, inv), step)
    [{:bind, {:exR, inv}}, union(truth(), literal(nil), premise, refl())]
  end

  def co_unroll(t) do
    post = coinduct(under(t), @x, hyp(0))
    image = mono(under(t), @x, up(nu(t)), post)
    yes = trans(@x, [{:bind, :unionL}, refl()], trans(t, hyp(0), image))
    inhab = union(@x, hyp(0), hyp(1), refl())
    bad = contradict(up(squash(diff(@x, t))), left(inhab), right(refl()))
    no = trans(:bot, empty_union(up(inc(@x, t)), bad), {:order, :bot})
    [{:bind, :exL}, {:order, {:split, @x, t}}, yes, no]
  end

  def co_fold(t) do
    step = inst(t, nu(t))
    coinduct(t, step, mono(t, nu(t), step, co_unroll(t)))
  end

  def coinduction(t, inv, step) do
    bound = {:join, nu(t), inv}
    closed = trans(inst(t, nu(t)), co_unroll(t), mono(t, nu(t), bound, inl(refl())))
    trans(bound, inr(refl()), coinduct(t, bound, [{:order, :casesOf}, closed, step]))
  end

  def induction(t, inv, step) do
    bound = {:meet, mu(t), inv}
    closed = trans(inst(t, mu(t)), mono(t, bound, mu(t), left(refl())), fold(t))
    trans(bound, least(t, bound, both(closed, step)), right(refl()))
  end
end
