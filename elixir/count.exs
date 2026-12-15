Code.require_file("load.exs", __DIR__)

defmodule Count do
  import ProofSTT
  alias ProofSTT.{Indexed, Recursion}

  def block do
    step = fn other ->
      fn child ->
        some_value(top(), fn n ->
          product(product(nil, n), child.(other, n))
        end)
      end
    end

    Indexed.declare([
      {{"even", "zero"}, fn _ -> product(nil, nil) end},
      {{"even", "succ"}, step.("odd")},
      {{"odd", "succ"}, step.("even")}
    ])
  end

  def proofs do
    {:ok, families} = block()
    step = {:pair, {:pure, nil}, {:down, [:right, :right, :right]}}

    arms = [
      {{"odd", "succ"}, step},
      {{"even", "zero"}, {:pure, nil}},
      {{"even", "succ"}, step}
    ]

    {:ok, p, termination, equation} = Indexed.dispatch(families, arms)
    :accepted = Recursion.verify(p, Recursion.trees(), termination)
    {:ok, termination, equation}
  end
end

{:ok, termination, equation} = Count.proofs()
IO.puts(if System.argv() == ["--equation"], do: equation, else: termination)
