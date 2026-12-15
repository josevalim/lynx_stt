defmodule ProofSTT.Foundation.OmegaReduction do
  @moduledoc """
  Drop the named boxes from an inclusion by quantifying over
  presentations of the hierarchy. The expansion keeps the original
  rank-zero arrow and verifies the old inclusion in an empty context.
  """
  import ProofSTT.Foundation.Types,
    only: [up: 1, every: 2, every_type: 1, single: 1, inc: 2, eqv: 2, imp: 2, not_p: 1]

  import ProofSTT.Foundation.OmegaTypes

  @x {:var, 0}
  @y {:var, 1}
  @truth {:lit, nil}
  @top {:neg, :bot}
  @pairs {:prod, @top, @top}
  @atoms {:neg, @pairs}
  @binary [:join, :meet, :prod, :arr]

  def plain?({:box, _}), do: false
  def plain?({op, t}) when op in [:all, :neg], do: plain?(t)
  def plain?({op, a, b}) when op in [:iUnion | @binary], do: plain?(a) and plain?(b)
  def plain?(_), do: true

  defp base, do: collect(not_p(inc({:arr, :bot, :bot}, {:arr, @x, :bot})))
  defp naturals, do: mu({:join, @truth, {:prod, @truth, @x}})
  defp leaves(l, j), do: {:meet, @atoms, fiber(l, successor(j))}
  defp label(l, e, j, x), do: {:iUnion, leaves(l, j), select(eqv(fiber(up(e), @x), up(x)), @x)}

  defp upper(l, e, a),
    do: {:iUnion, naturals(), label(up(l), up(e), @x, {:meet, fiber(up(l), @x), up(a)})}

  defp presentation(l, e) do
    a = fiber(up(up(l)), @y)
    b = fiber(up(up(l)), @x)
    origin = eqv(fiber(l, @truth), base())
    cover = inc(@atoms, {:iUnion, naturals(), fiber(up(l), @x)})
    separate = every(naturals(), every(naturals(), imp(not_p(eqv(@y, @x)), inc(a, {:neg, b}))))
    d = fiber(up(l), @x)
    pairing = every(naturals(), eqv({:meet, d, @pairs}, {:prod, d, d}))
    bounded = every(naturals(), every(leaves(up(l), @x), inc(fiber(up(up(e)), @x), a)))
    full = every(naturals(), for_sets(d, single(label(up(up(l)), up(up(e)), @y, @x))))
    {:meet, origin, {:meet, cover, {:meet, separate, {:meet, pairing, {:meet, bounded, full}}}}}
  end

  defp convert({:box, t}, n), do: upper({:var, n + 1}, {:var, n}, convert(t, n))
  defp convert({:neg, t}, n), do: {:neg, convert(t, n)}
  defp convert({:all, t}, n), do: {:all, convert(t, n + 1)}
  defp convert({:iUnion, a, b}, n), do: {:iUnion, convert(a, n), convert(b, n + 1)}
  defp convert({op, a, b}, n) when op in @binary, do: {op, convert(a, n), convert(b, n)}
  defp convert(t, _), do: t

  defp body(t), do: convert(up(up(t)), 0)

  def query(a, b), do: every_type(every_type(imp(presentation(@y, @x), inc(body(a), body(b)))))
  def hide({a, b, rs}), do: {@truth, query(a, b), [{:presentation, {:hide, a, b}} | rs]}
  def restore(a, b, rs), do: {a, b, [{:presentation, :restore} | rs]}
end
