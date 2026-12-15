defmodule ProofSTT.Foundation.Eliminate do
  @moduledoc """
  Turn a checked fact about a closed domain A into an explicit proof
  that totality(A) equals a type without indexed unions. Replay never
  uses the classification of an arbitrary domain as an oracle.
  """
  alias ProofSTT.Foundation.{Checker, Visibility}
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive

  @x {:var, 0}
  @nil_t {:lit, nil}

  defp candidate({a, :bot}), do: {:empty, a}
  defp candidate({_, {:iUnion, {:meet, a, _}, _}}), do: {:wide, a}

  defp candidate({_, {:meet, {:meet, _, {:neg, {:iUnion, {:meet, a, _}, _}}}, _}}),
    do: {:nil_only, a}

  defp candidate(_), do: :error

  defp subject(:empty, a), do: {a, :bot}
  defp subject(:nil_only, a), do: {truth(), eqv(a, @nil_t)}
  defp subject(:wide, a), do: {truth(), squash(diff(a, @nil_t))}

  def target(:empty, _), do: funs()
  def target(:nil_only, _), do: Visibility.at_nil(top())
  def target(:wide, a), do: Visibility.compile(totality(a))

  def convert({prior, {x, y, steps}} = proof) do
    with {d, a} <- candidate({x, y}),
         true <- subject(d, a) == {x, y},
         true <- Checker.valid?(proof) do
      b = target(d, a)
      goal = totality(a)
      {fwd, rev} = inclusions(d, a, steps)

      out =
        bundle(truth(), eqv(goal, b), both(reflect(goal, b, fwd), reflect(b, goal, rev)), prior)

      {:ok, out}
    else
      _ -> :error
    end
  end

  defp arr(p, q), do: [{:call, :arr}, p, q]
  defp neg(p), do: [{:order, :neg}, p]
  defp mono(h), do: both(left(arr(h, refl())), right(neg([{:bind, :unionMono}, h, refl()])))

  defp inclusions(:empty, a, h) do
    vacuous = arr(h, {:order, :bot})
    never = [{:order, :disjoint}, trans(:bot, empty_union(a, h), {:order, :bot})]
    {left({:call, :kind}), both(vacuous, never)}
  end

  defp inclusions(:nil_only, a, h) do
    from_nil = read(@nil_t, a, trans(eqv(a, @nil_t), h, right(refl())))
    to_nil = read(a, @nil_t, trans(eqv(a, @nil_t), h, left(refl())))
    join = union(@nil_t, literal(nil), refl(), refl())
    only = [{:order, :unique}, literal(nil), hyp(0), hyp(1)]
    remove = [{:bind, :unionL}, arr(only, refl())]
    t = totality(@nil_t)

    {trans(t, mono(from_nil), both(left(refl()), right(neg(join)))),
     trans(t, both(left(refl()), right(neg(remove))), mono(to_nil))}
  end

  defp inclusions(:wide, a, h) do
    rest = diff(a, @nil_t)

    bad = [
      {:order, {:empty, truth()}},
      literal(nil),
      trans(squash(rest), hyp(1), empty_union(rest, hyp(0)))
    ]

    arg = trans(up(diff(rest, :bot)), hyp(1), left(refl()))
    member = trans(up(rest), arg, left(refl()))
    different = trans(up(rest), arg, right(refl()))
    witness = union(@x, hyp(0), member, arr(different, refl()))
    good = both(left({:call, :kind}), right(neg(witness)))
    active = cut(truth(), squash(rest), h, [{:order, {:split, rest, :bot}}, bad, good])
    {[{:call, :expose}, active], {:call, :restore}}
  end
end
