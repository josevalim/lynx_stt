defmodule ProofSTT.Foundation.Calculus do
  @moduledoc """
  Translate dependent expressions to the existing universe algebra.
  A sort tag of zero selects proofs, a positive tag mathematical graphs.
  This front end checks scope even in erased branches. Replay verifies
  the translated claim. It does not reconstruct a source typing tree.
  """
  alias ProofSTT.Wire

  alias ProofSTT.Foundation.{
    Types,
    UniverseProof,
    UniverseTypes,
    Universes,
    Quotients,
    OmegaTypes
  }

  import ProofSTT.Foundation.LevelProof,
    only: [hyp: 1, both: 2, trans: 3, universal: 1, witness: 4]

  @x {:var, 0}
  @truth {:lit, nil}
  @refl {:order, :refl}
  @one {:order, {:literal, nil}}
  defguardp level(i) when is_integer(i) and i >= 0

  def sort(0), do: UniverseTypes.power(@truth)
  def sort(i) when level(i) and i > 0, do: UniverseTypes.inner(i - 1)
  def imax(i, 0) when level(i), do: 0
  def imax(i, j) when level(i) and level(j), do: max(i, j)

  def scoped?(t, n \\ 0)
  def scoped?(_, n) when not level(n), do: false
  def scoped?({:core, t}, n), do: Wire.expression?(t) and OmegaTypes.valid?(t, n)
  def scoped?({:var, i}, n), do: level(i) and i < n
  def scoped?({:sort, i}, _), do: level(i)
  def scoped?({op, v}, _) when op in [:point, :singleton], do: Wire.value?(v)
  def scoped?({op, a}, n) when op in [:fst, :snd, :trunc], do: scoped?(a, n)

  def scoped?({op, i, a, b}, n) when op in [:pi, :lam] and level(i),
    do: scoped?(a, n) and scoped?(b, n + 1)

  def scoped?({:apply, i, f, x}, n) when level(i), do: scoped?(f, n) and scoped?(x, n)

  def scoped?({op, a, b}, n) when op in [:sigma, :collapse, :descend],
    do: scoped?(a, n) and scoped?(b, n + 1)

  def scoped?({:classOf, a, r, x}, n), do: scoped?(a, n) and scoped?(r, n) and scoped?(x, n)

  def scoped?({op, a, b}, n) when op in [:pair, :equal, :quot],
    do: scoped?(a, n) and scoped?(b, n)

  def scoped?(t, _), do: t in [:trivial, :void]

  def term(t, n \\ 0) do
    if scoped?(t, n),
      do: encode(t),
      else: raise(ArgumentError, "malformed or out-of-scope expression")
  end

  defp el(a), do: UniverseTypes.read_set(encode(a))
  defp encode({:core, t}), do: t
  defp encode({:var, _} = x), do: x
  defp encode({:sort, i}), do: {:box, sort(i)}
  defp encode(:void), do: {:box, :bot}
  defp encode({:point, v}), do: {:lit, v}
  defp encode({:singleton, v}), do: {:box, {:lit, v}}
  defp encode({:pi, 0, a, b}), do: {:box, Types.every(el(a), el(b))}
  defp encode({:pi, _, a, b}), do: {:box, UniverseTypes.pi_space(el(a), el(b))}
  defp encode({:lam, 0, _, _}), do: @truth
  defp encode({:lam, _, a, t}), do: UniverseTypes.lambda(el(a), encode(t))
  defp encode({:apply, 0, _, _}), do: @truth
  defp encode({:apply, _, f, x}), do: UniverseTypes.app(encode(f), encode(x))
  defp encode({:sigma, a, b}), do: {:box, Types.sigma(el(a), el(b))}
  defp encode({:pair, x, y}), do: {:prod, encode(x), encode(y)}
  defp encode({:fst, p}), do: UniverseTypes.left(encode(p))
  defp encode({:snd, p}), do: UniverseTypes.right(encode(p))
  defp encode({:equal, x, y}), do: {:box, Types.same(encode(x), encode(y))}
  defp encode(:trivial), do: @truth
  defp encode({:trunc, a}), do: {:box, Types.squash(el(a))}
  defp encode({:collapse, a, t}), do: {:iUnion, el(a), encode(t)}
  defp encode({:quot, a, r}), do: {:box, Quotients.quotient(el(a), el(r))}
  defp encode({:classOf, a, r, x}), do: Quotients.rep(el(a), el(r), encode(x))
  defp encode({:descend, q, t}), do: Quotients.descend(encode(q), encode(t))

  def claim(judgment, n \\ 0)
  def claim({:form, a, i}, n) when level(i), do: Types.typed(term(a, n), sort(i))
  def claim({:typed, t, a}, n), do: Types.typed(term(t, n), UniverseTypes.read_set(term(a, n)))
  def claim({:convert, x, y}, n), do: Types.eqv(term(x, n), term(y, n))

  def claim({:respects, a, r, t}, n),
    do:
      Quotients.respects(
        UniverseTypes.read_set(term(a, n)),
        UniverseTypes.read_set(term(r, n)),
        term(t, n + 1)
      )

  def claim({:constant, a, t}, n) do
    d = UniverseTypes.read_set(term(a, n))
    body = term(t, n + 1)
    Types.every(d, Types.every(Types.up(d), Types.eqv(Types.up(body), Types.under(body))))
  end

  @doc "Check a wire proof of a translated closed judgment at exactly the indicated height."
  def proves?(text, h, judgment) when level(h) do
    with {:ok, {us, @truth, goal, _} = c} <- Wire.decode_universes(text),
         true <- length(us) == h and goal == claim(judgment) do
      Universes.valid?(c)
    else
      _ -> false
    end
  rescue
    ArgumentError -> false
    FunctionClauseError -> false
  end

  def identity(i) when level(i) do
    {:typed, {:lam, i, {:sort, i}, {:lam, i, @x, @x}},
     {:pi, i, {:sort, i}, {:pi, i, @x, {:var, 1}}}}
  end

  @doc "Prop itself lies in the first data universe."
  def prop_sort do
    d = sort(1)

    UniverseProof.schema(
      {:naming, {:intro, d, sort(0)}},
      [
        {:formation, d, {:power, @truth}},
        UniverseProof.close(0),
        {:formation, d, {:literal, nil}},
        UniverseProof.close(0)
      ]
    )
  end

  @doc "Give an explicit derivation of x = x over the entire carrier."
  def reflexive do
    p = Types.every(Types.top(), Types.same(@x, @x))
    w = witness(@x, hyp(0), both(@refl, @refl), @refl)

    UniverseProof.proof(
      Types.typed(@truth, p),
      both(@one, UniverseProof.reflect(@truth, p, universal(w)))
    )
  end

  @doc "A data point inhabits the decoding of its singleton code."
  def point(v) do
    a = {:lit, v}
    b = UniverseTypes.read_set({:box, a})
    d = sort(1)

    decode = [
      {:naming, {:decode, a}},
      {:naming, {:smallOf, d, a}},
      {:formation, d, {:literal, v}},
      UniverseProof.close(0)
    ]

    read = [{:derived, :external}, trans(Types.eqv(b, a), decode, [{:order, :right}, @refl])]

    UniverseProof.proof(
      claim({:typed, {:point, v}, {:singleton, v}}),
      both({:order, {:literal, v}}, UniverseProof.reflect(a, b, read))
    )
  end
end
