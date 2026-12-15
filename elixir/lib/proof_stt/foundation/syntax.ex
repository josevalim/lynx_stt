defmodule ProofSTT.Foundation do
  @moduledoc """
  Construct types and proofs for the closure calculus. Binder functions
  only construct trees. Verification consumes the resulting finite data.

      import ProofSTT.Foundation

      id = identity()
      spec = all(fn a -> pi(a, fn x -> x end) end)
      {:ok, json} = inclusion(id, spec)
      :accepted = ProofSTT.Foundation.Checker.check(json)
  """
  alias ProofSTT.Foundation.{Search, Types}

  def top, do: Types.top()
  def bottom, do: :bot
  def truth, do: Types.truth()
  def empty_list, do: truth()
  def atom(name) when is_atom(name), do: atom(Atom.to_string(name))
  def atom(name) when is_binary(name), do: Types.atom(name)
  def closure(body, env \\ []), do: Types.lam(body, env)
  def identity, do: closure({:var, 0})
  def product(a, b), do: {:prod, a, b}
  def union(a, b), do: {:join, a, b}
  def intersection(a, b), do: {:meet, a, b}
  def complement(a), do: {:neg, a}
  def difference(a, b), do: Types.diff(a, b)
  def arrow(a, b), do: {:arr, a, b}
  defdelegate total(a, b), to: Types
  defdelegate totality(a), to: Types
  defdelegate strong(a, b), to: Types
  defdelegate success(a, b), to: Types
  defdelegate strict_domain(a), to: Types
  defdelegate strict_codomain(b), to: Types
  defdelegate returns(f, x, y), to: Types
  defdelegate fails_at(f, x), to: Types
  defdelegate diverges_at(f, x), to: Types
  defdelegate image(f, x), to: Types
  defdelegate domain(f), to: Types
  defdelegate range(f), to: Types
  defdelegate graph(f), to: Types
  defdelegate behavioral(f, g), to: Types
  defdelegate approximates(x, y), to: Types
  defdelegate contextual(x, y), to: Types
  defdelegate simulation(), to: Types
  defdelegate implements(f, a, r), to: Types
  defdelegate when_true(p, t), to: Types
  defdelegate same(x, y), to: Types
  defdelegate typed(x, a), to: Types
  def implies(p, q), do: Types.imp(p, q)
  def refute(p), do: Types.not_p(p)
  def inhabited(a), do: Types.squash(a)
  def subtype(a, b), do: Types.inc(a, b)
  def equal(a, b), do: Types.eqv(a, b)
  def member(x, a), do: Types.mem(x, a)

  def all(f), do: {:all, bind(f)}
  def some_type(f), do: Types.ex(bind(f))
  def all_types(f), do: Types.every_type(bind(f))
  def indexed_union(a, f), do: {:iUnion, a, bind(f)}
  def indexed_intersection(a, f), do: Types.inter(a, bind(f))
  def every(a, f), do: Types.every(a, bind(f))
  def exists(a, f), do: indexed_union(a, f)
  def refine(a, f), do: Types.refinement(a, bind(f))
  def sigma(a, f), do: Types.sigma(a, bind(f))
  def pi(a, f), do: Types.pi(a, bind(f))
  def partial_pi(a, f), do: Types.partial_pi(a, bind(f))
  def list(a), do: Types.list_of(a)

  def recursive(f), do: fixed(Types.recursive(bind(f)))
  def corecursive(f), do: fixed(Types.corecursive(bind(f)))

  defp fixed(result) do
    case result do
      {:ok, t} ->
        t

      :error ->
        raise ArgumentError, "a mixed or negative body needs separate monotonicity evidence"
    end
  end

  defp bind(f) when is_function(f, 1) do
    ref = make_ref()
    abstract(f.({:name, ref}), ref, 0)
  end

  # Lower one fresh name. The domain of a union stays in the old scope.
  defp abstract({:name, ref}, ref, n), do: {:var, n}
  defp abstract({:neg, a}, ref, n), do: {:neg, abstract(a, ref, n)}
  defp abstract({:all, b}, ref, n), do: {:all, abstract(b, ref, n + 1)}

  defp abstract({:iUnion, a, b}, ref, n),
    do: {:iUnion, abstract(a, ref, n), abstract(b, ref, n + 1)}

  defp abstract({op, a, b}, ref, n) when op in [:prod, :arr, :join, :meet],
    do: {op, abstract(a, ref, n), abstract(b, ref, n)}

  defp abstract(t, _, _), do: t

  @doc "Infer and verify a total contract for a quoted unary function."
  def infer(ast, opts \\ []), do: ProofSTT.Foundation.Program.infer(ast, opts)

  @doc "Check a quoted unary function against a supplied contract."
  def verify(ast, contract, opts \\ []),
    do: ProofSTT.Foundation.Program.verify(ast, contract, opts)

  @doc "Search for 1 ⊆ p. A successful result contains the complete certificate."
  def prove(p, opts \\ []), do: inclusion(truth(), p, opts)

  @doc "Search for an inclusion or supply an explicit prefix with :auto holes."
  def inclusion(a, b, opts \\ []), do: Search.prove(a, b, opts)
end
