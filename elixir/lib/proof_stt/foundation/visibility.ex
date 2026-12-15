defmodule ProofSTT.Foundation.Visibility do
  @moduledoc """
  Compile a type to a type without indexed unions. At a closure with
  some completed call on a value other than [],
  it tests the original type. Everywhere else it denotes false.
  """
  import ProofSTT.Foundation.Types
  @x {:var, 0}
  @y {:var, 1}
  @z {:var, 2}

  def input(a), do: diff(funs(), {:arr, a, :bot})
  def at_nil(b), do: diff({:arr, truth(), b}, {:arr, truth(), :bot})
  defp implies(a, b), do: {:join, {:neg, a}, b}

  defp singleton do
    split = {:join, {:arr, @y, @x}, {:arr, @y, {:neg, @x}}}
    {:meet, {:neg, {:arr, @x, :bot}}, {:all, split}}
  end

  defp some_one(p), do: ex({:meet, singleton(), p})
  defp all_one(p), do: {:all, implies(singleton(), p)}

  # Slot 0 names the point being tested. Swap it back to the front
  # below a binder. For a product, bind two singleton sets.
  def member(:bot), do: :bot
  def member({:lit, _} = v), do: {:arr, @x, v}
  def member({:var, n}), do: {:arr, @x, {:var, n + 1}}
  def member({:neg, a}), do: {:neg, member(a)}
  def member({:all, b}), do: {:all, swap(member(b))}
  def member({op, a, b}) when op in [:meet, :join], do: {op, member(a), member(b)}

  def member({:iUnion, a, b}) do
    some_one({:meet, under(member(a)), swap(member(b))})
  end

  def member({:prod, a, b}) do
    inner = {:meet, under(under(member(b))), {:arr, @z, {:prod, @y, @x}}}
    some_one({:meet, under(member(a)), some_one(inner)})
  end

  def member({:arr, a, b}) do
    finished = {:arr, @z, diff({:arr, @y, @x}, {:arr, @y, :bot})}
    results = all_one(implies(finished, under(under(member(b)))))
    safe = {:meet, {:arr, @y, {:arr, @x, top()}}, results}
    {:meet, {:arr, @x, funs()}, all_one(implies(under(member(a)), safe))}
  end

  def compile(a) do
    test = {:meet, lam(@x), {:meet, singleton(), member(a)}}
    ex({:meet, @x, input({:prod, test, atom("")})})
  end

  def plain?({:iUnion, _, _}), do: false
  def plain?({op, a}) when op in [:neg, :all], do: plain?(a)
  def plain?({op, a, b}) when op in [:meet, :join, :arr, :prod], do: plain?(a) and plain?(b)
  def plain?({op, _}) when op in [:var, :lit], do: true
  def plain?(a), do: a == :bot
end
