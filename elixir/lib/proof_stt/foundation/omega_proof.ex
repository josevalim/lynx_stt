defmodule ProofSTT.Foundation.OmegaProof do
  @moduledoc """
  Generate proofs whose rank is bound inside the claim. The proof of
  identity introduces one arbitrary rank and then one arbitrary set.
  """
  alias ProofSTT.Foundation.Omega
  import ProofSTT.Foundation.LevelProof, only: [both: 2, universal: 1, generalize: 1, hyp: 1]
  import ProofSTT.Foundation.Types, only: [every: 2, every_type: 1, typed: 2, eqv: 2, inst: 2]
  import ProofSTT.Foundation.OmegaTypes
  @truth {:lit, nil}
  @x {:var, 0}
  @y {:var, 1}

  def proof(a, b, rs), do: {a, b, List.flatten(rs)}
  def have_type(n, x, a), do: both(hyp(n), [{:derived, {:internal, x, a}}, hyp(n + 1)])
  def index(n, i), do: have_type(n, {:var, i}, numbers())

  def each(r) do
    {p, []} = Omega.universe(@x, r)
    proof(@truth, every(numbers(), p), universal([{:universe, @x, r}, index(0, 0)]))
  end

  def each_set(r) do
    {p, []} = Omega.universe(@y, r)

    proof(
      @truth,
      every(numbers(), every_type(p)),
      universal(generalize([{:universe, @y, r}, index(0, 1)]))
    )
  end

  def rebox do
    r = {:closeBox, @x}
    {p, [_]} = Omega.universe(@y, r)
    k = universal([{:universe, @y, r}, index(2, 1), have_type(0, @x, universe_at(rank_at(@y)))])
    proof(@truth, every(numbers(), every(universe_at(rank_at(@x)), p)), universal(k))
  end

  def identity do
    d = rank_at(@y)
    p = typed(lambda(d, @x, @x), pi_space(d, @x, @y))

    k = [
      {:map, @y, {:intro, @x, @y, @x}},
      index(0, 1),
      have_type(0, @x, {:meet, rank_at({:var, 2}), @y})
    ]

    proof(@truth, every(numbers(), every_type(p)), universal(generalize(k)))
  end

  def fixed(t) do
    proof(@truth, eqv(mu(t), inst(t, mu(t))), [
      {:derived, {:fixed, t}},
      {:derived, {:positive, t}}
    ])
  end
end
