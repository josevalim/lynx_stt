defmodule ProofSTT.Foundation.UniverseTruth do
  @moduledoc """
  Quote inclusions in a strictly smaller hereditary universe. These
  instructions construct syntax and proof obligations only. In
  particular they never invoke an oracle for semantic subtyping.
  """
  alias ProofSTT.Foundation.{OmegaTypes, Types}
  import ProofSTT.Foundation.Types, only: [up: 1, eqv: 2, inc: 2, ex: 1]
  import ProofSTT.Foundation.OmegaTypes, only: [select: 2, fiber: 2]
  import ProofSTT.Foundation.UniverseTypes, only: [refine: 2, region: 0, small: 1]
  import ProofSTT.Foundation.UniverseProgram, only: [base: 1]
  import ProofSTT.Foundation.UniverseBridge, only: [code: 1, local_equations: 2]

  import ProofSTT.Foundation.UniverseStrata,
    only: [domain: 1, model: 2, stratum: 1, equivalent: 2]

  @truth {:lit, nil}
  @x {:var, 0}
  @y {:var, 1}

  def interpret(d, t) do
    row = fiber(fiber(@x, @truth), up(up(t)))
    body = ex(select(local_equations(@x, @y), row))
    ex(select(eqv(@x, up(domain(d))), body))
  end

  def reflects(d), do: refine(region(), inc(@truth, interpret(up(d), @x)))
  defp query(d, a, b), do: inc({:lit, code(inc(a, b))}, reflects(d))
  defp statement(d, a, b), do: inc(model(d, a), model(d, b))

  # A variable index is serialized in unary. Validate the entire term
  # first, so that each index is bounded by the size of its syntax.
  defp ready?({:runtime, _, _}), do: true
  defp ready?({:read, _, t}), do: OmegaTypes.valid?(t, 0)
  defp ready?({:direct, _, a, b}), do: Types.scoped?(a, 0) and Types.scoped?(b, 0)

  defp ready?({op, _, a, b}) when op in [:test, :quote, :unquote],
    do: OmegaTypes.valid?(a, 0) and OmegaTypes.valid?(b, 0)

  def schema(r, n, g) do
    if ready?(r) do
      {title, premises} = facts(r)
      {title, Enum.map(premises, &{n, {g, @truth, &1}})}
    else
      :fail
    end
  end

  defp facts({:runtime, d, a}),
    do: {eqv(model(d, base(a)), base(a)), [stratum(d)]}

  defp facts({:read, d, t}),
    do: {eqv(interpret(d, {:lit, code(t)}), model(d, t)), [stratum(d), small(d)]}

  defp facts({:test, d, a, b}),
    do: {equivalent(query(d, a, b), statement(d, a, b)), [stratum(d), small(d)]}

  defp facts({:quote, d, a, b}),
    do: {query(d, a, b), [stratum(d), small(d), statement(d, a, b)]}

  defp facts({:unquote, d, a, b}),
    do: {statement(d, a, b), [stratum(d), small(d), query(d, a, b)]}

  defp facts({:direct, d, a, b}),
    do: {query(d, base(a), base(b)), [stratum(d), small(d), inc(base(a), base(b))]}
end
