defmodule ProofSTT do
  @moduledoc """
  Build formulas with scoped Elixir binders and obtain portable certificates.

      import ProofSTT

      claim = all(fn a ->
        all(fn b -> implies(subtype(a,b), subtype(list(a),list(b))) end)
      end)

      {:ok, json} = prove(claim)
      :accepted = ProofSTT.Checker.check(json)

  Binder functions build finite syntax and run only while elaborating trusted
  Elixir code. The verifier accepts JSON data and never evaluates Elixir code.
  """
  alias ProofSTT.{Algebra, Search}

  def top, do: Algebra.top()
  def bottom, do: :bot
  def atom(name) when is_binary(name), do: {:atom, name}
  def union(a, b), do: {:join, a, b}
  def intersection(a, b), do: {:meet, a, b}
  def complement(a), do: {:neg, a}
  def product(a, b), do: {:prod, a, b}
  def arrow(a, b), do: {:arr, a, b}
  def identity, do: {:lam, {:var, 0}}
  def implies(a, b), do: Algebra.imp(a, b)
  def subtype(a, b), do: Algebra.inc(a, b)
  def equal(a, b), do: Algebra.eqv(a, b)
  def list(a), do: {:list, a}
  def fiber(r, x), do: {:fiber, r, x}

  def all(f), do: {:bind, :all, nil, f}
  def exists(f), do: {:bind, :exists, nil, f}
  def all_prop(f), do: {:bind, :prop, nil, f}
  def every(a, f), do: {:bind, :every, a, f}
  def some_value(a, f), do: {:bind, :some, a, f}
  def pi(a, f), do: {:bind, :pi, a, f}
  @doc "A dependent pair represented by a two-element list."
  def dep_pair(a, f), do: {:bind, :dep_pair, a, f}

  @doc "The extensional identity type with nil as its only possible witness."
  def id_type(x, y), do: intersection(nil, equal(x, y))
  def sigma(a, f), do: {:bind, :sigma, a, f}
  def recursive(f), do: {:bind, :mu, nil, f}

  @doc "Infer a contract from quoted syntax. Returns {:ok, type, certificate} on success."
  def infer(ast), do: ProofSTT.Infer.infer(ast)

  @doc "Check a quoted unary function against an explicit contract."
  def verify(ast, contract), do: ProofSTT.Infer.verify(ast, elaborate(contract))

  def elaborate(t), do: lower(t, [])

  @doc false
  def elaborate(t, ids), do: lower(t, ids)

  def prove(claim), do: inclusion(top(), claim)
  def inclusion(a, b), do: Search.prove(elaborate(a), elaborate(b))

  defp lower({:bound, id}, env) do
    case Enum.find_index(env, &(&1 == id)) do
      nil -> raise ArgumentError, "escaped bound variable"
      i -> {:var, i}
    end
  end

  defp lower({:bind, op, domain, f}, env) when is_function(f, 1) do
    id = make_ref()
    a = lower(domain, env)
    b = lower(f.({:bound, id}), [id | env])

    case op do
      :all ->
        {:all, b}

      :exists ->
        Algebra.ex(b)

      :prop ->
        Algebra.every_prop(b)

      :every ->
        Algebra.every(a, b)

      :some ->
        Algebra.some_val(a, b)

      :pi ->
        Algebra.pi(a, b)

      :dep_pair ->
        ProofSTT.Dependent.sum(a, b)

      :sigma ->
        Algebra.sigma(a, b)

      :mu ->
        unless Algebra.positive?(b),
          do: raise(ArgumentError, "negative occurrence of recursive variable")

        Algebra.mu(b)
    end
  end

  defp lower({:list, a}, env), do: Algebra.list_of(lower(a, env))
  defp lower({:fiber, r, x}, env), do: Algebra.fiber(lower(r, env), lower(x, env))
  defp lower({:neg, a}, env), do: {:neg, lower(a, env)}

  defp lower({op, a, b}, env) when op in [:prod, :meet, :join, :arr],
    do: {op, lower(a, env), lower(b, env)}

  defp lower({:atom, s} = a, _) when is_binary(s), do: a
  defp lower({:lam, _} = f, _), do: f
  defp lower(a, _) when a in [nil, :bot], do: a
  defp lower(_, _), do: raise(ArgumentError, "expected a type expression")
end
