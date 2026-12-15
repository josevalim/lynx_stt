defmodule ProofSTT.Foundation.UniverseReduction do
  @moduledoc """
  Reconstruct a box-free inclusion over the well-founded domain. One
  quantified relation assigns contents to abstract names. Smallness
  uses the nonexistence of a separating family of tables.
  """
  import ProofSTT.Foundation.Types,
    only: [up: 1, every: 2, every_type: 1, single: 1, inc: 2, eqv: 2, imp: 2, not_p: 1]

  import ProofSTT.Foundation.OmegaTypes, only: [collect: 1, mu: 1, fiber: 2]
  import ProofSTT.Foundation.UniverseTypes, only: [refine: 2, small: 1, inner: 1]

  @x {:var, 0}
  @y {:var, 1}
  @truth {:lit, nil}
  @top {:neg, :bot}
  defp base, do: collect(not_p(inc({:arr, :bot, :bot}, {:arr, @x, :bot})))
  defp labels, do: {:neg, {:join, base(), {:prod, @top, @top}}}

  defp positions(a) do
    alphabet = {:join, a, base()}
    {:prod, mu({:join, @truth, {:prod, up(alphabet), @x}}), base()}
  end

  defp distinguish(b, r) do
    line = fn z -> {:meet, up(up(b)), fiber(up(up(r)), z)} end
    every(@top, every(@top, imp(eqv(line.(@y), line.(@x)), eqv(@y, @x))))
  end

  def intrinsic(a), do: every_type(not_p(distinguish(positions(up(a)), @x)))

  defp rebox(r, t), do: refine(labels(), eqv(fiber(up(r), @x), up(t)))

  defp grow(r, d),
    do: {:join, base(), {:join, {:prod, d, d}, refine(labels(), inc(fiber(up(r), @x), up(d)))}}

  defp frame(r) do
    bounded = every(labels(), intrinsic(fiber(up(r), @x)))
    full = every_type(imp(intrinsic(@x), single(rebox(up(r), @x))))
    generated = every_type(imp(inc(grow(up(r), @x), @x), inc(@top, @x)))
    {:meet, bounded, {:meet, full, generated}}
  end

  defp convert({:box, t}, n), do: rebox({:var, n}, convert(t, n))
  defp convert({:neg, t}, n), do: {:neg, convert(t, n)}
  defp convert({:all, t}, n), do: {:all, convert(t, n + 1)}
  defp convert({:iUnion, a, b}, n), do: {:iUnion, convert(a, n), convert(b, n + 1)}
  defp convert({op, a, b}, n), do: {op, convert(a, n), convert(b, n)}
  defp convert(t, _), do: t

  defp body(t), do: convert(up(t), 0)
  def query(a, b), do: every_type(imp(frame(@x), inc(body(a), body(b))))

  def expose(us, a, b) do
    premise = if us == [], do: @truth, else: small(inner(length(us) - 1))
    query(@truth, imp(premise, inc(a, b)))
  end

  def hide({us, a, b, rs}),
    do: {[], @truth, expose(us, a, b), [{:presentation, {:hide, us, a, b}} | rs]}

  def restore(us, a, b, rs), do: {us, a, b, [{:presentation, {:restore, us}} | rs]}
end
