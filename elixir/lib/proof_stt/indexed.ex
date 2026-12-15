defmodule ProofSTT.Indexed do
  @moduledoc """
  Mutually recursive indexed families in one positive recursive type.
  A clause constrains the pair of its index and payload, and may refer
  to any family in the block using the supplied two-argument function.
  """
  import ProofSTT
  alias ProofSTT.{Algebra, Recursion, Search}
  defstruct [:keys, :body, :data]

  def declare(clauses) do
    keys =
      Enum.map(clauses, fn {{s, k}, f} when is_binary(s) and is_binary(k) and is_function(f, 1) ->
        {s, k}
      end)

    if keys != Enum.uniq(keys), do: throw(:duplicate_constructor)
    families = MapSet.new(keys, &elem(&1, 0))

    # Capture the self variable once, outside the clauses' own binders.
    id = make_ref()

    child = fn family, index ->
      unless MapSet.member?(families, family), do: throw(:unknown_family)
      select({:bound, id}, family, index)
    end

    body =
      Enum.reduce(Enum.reverse(clauses), bottom(), fn {{s, k}, shape}, acc ->
        fields = intersection(product(top(), top()), shape.(child))
        union(product(atom(s), product(atom(k), fields)), acc)
      end)

    t = elaborate(body, [id])

    if Algebra.positive?(t) do
      {:ok, %__MODULE__{keys: keys, body: t, data: Algebra.mu(t)}}
    else
      {:error, :negative_recursion}
    end
  catch
    reason when is_atom(reason) -> {:error, reason}
  end

  defp select(self, family, i),
    do: intersection(self, product(atom(family), product(top(), product(i, top()))))

  @doc "Return the expanded type of one family at a closed index."
  def at_index(%__MODULE__{} = block, family, index) do
    unless List.keymember?(block.keys, family, 0), do: raise(ArgumentError, "unknown family")
    select(block.data, family, elaborate(index))
  end

  defp entries(keys, arms) do
    provided = Enum.map(arms, &elem(&1, 0))

    cond do
      Enum.uniq(provided) != provided -> {:error, :duplicate_branch}
      provided -- keys != [] -> {:error, {:unknown, provided -- keys}}
      keys -- provided != [] -> {:error, {:missing, keys -- provided}}
      true -> :ok
    end
  end

  @doc "One proof per constructor. Each can use the recursive type intersected with the invariant."
  def induction(%__MODULE__{} = block, invariant, arms) do
    with :ok <- entries(block.keys, arms) do
      rhs = elaborate(invariant)
      i = intersection(block.data, rhs)
      branches = Map.new(arms)
      cases = Enum.map(block.keys, fn key -> [:casesOf, Map.fetch!(branches, key)] end)

      proof = [
        {:trans, i},
        {:allL, i},
        :casesOf,
        :exclude,
        {:reflect, Algebra.inst(block.body, i), i},
        :both,
        {:fold, block.body},
        {:mono, block.body, i, block.data},
        :left,
        :refl,
        cases,
        {:bool, 1},
        :refl,
        :right,
        :refl
      ]

      Search.finish_shared(block.data, rhs, List.flatten(proof))
    end
  end

  @doc "Check coverage, then compile the constructor cases to a recursive program."
  def dispatch(%__MODULE__{} = block, arms) do
    with :ok <- entries(block.keys, arms) do
      plan =
        Enum.reduce(Enum.reverse(arms), {:pure, nil}, fn {{s, k}, action}, rest ->
          test = {:pair, atom(s), {:pair, atom(k), {:pair, :any, :any}}}
          {:branch, test, action, rest}
        end)

      with {:ok, termination} <- Recursion.structural(plan),
           {:ok, equation} <- Recursion.unfolding(plan) do
        {:ok, plan, termination, equation}
      end
    end
  end
end
