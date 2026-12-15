Code.require_file("../load.exs", __DIR__)

defmodule ProofSTT.IndexedTest do
  import ProofSTT
  alias ProofSTT.{Checker, Indexed, Recursion, Wire}

  defp lean(name) do
    {json, 0} = System.cmd(Path.expand(".lake/build/bin/algebra"), ["--example", name])
    json
  end

  defp same(json, example) do
    {:ok, {l, r, _}} = Wire.decode(json)
    {:ok, {^l, ^r, _}} = Wire.decode(lean(example))
  end

  def run do
    z = {{"even", "zero"}, fn _ -> product(nil, nil) end}

    succ = fn s, t ->
      {{s, "succ"},
       fn child ->
         some_value(top(), fn n -> product(product(nil, n), child.(t, n)) end)
       end}
    end

    {:ok, block} = Indexed.declare([z, succ.("even", "odd"), succ.("odd", "even")])
    {:error, :duplicate_constructor} = Indexed.declare([z, z])
    {:error, :unknown_family} = Indexed.declare([succ.("even", "odd")])

    {:error, :negative_recursion} =
      Indexed.declare([
        {{"a", "loop"}, fn child -> product(nil, complement(child.("a", nil))) end}
      ])

    true = ProofSTT.Algebra.scoped?(Indexed.at_index(block, "even", nil), 0)

    step = {:pair, {:pure, nil}, {:down, [:right, :right, :right]}}
    arms = [{{"odd", "succ"}, step}, {{"even", "zero"}, {:pure, nil}}, {{"even", "succ"}, step}]
    {:error, {:missing, [{"odd", "succ"}]}} = Indexed.dispatch(block, tl(arms))
    {:error, :duplicate_branch} = Indexed.dispatch(block, [hd(arms) | arms])

    {:error, {:unknown, [{"odd", "zero"}]}} =
      Indexed.dispatch(block, [{{"odd", "zero"}, step} | arms])

    {:error, :requires_proof} =
      Indexed.dispatch(block, [{{"odd", "succ"}, {:down, []}} | tl(arms)])

    {:ok, p, termination, equation} = Indexed.dispatch(block, arms)
    :accepted = Recursion.verify(p, Recursion.trees(), termination)
    :rejected = Recursion.verify(p, Recursion.trees(), equation)
    :rejected = Recursion.verify(p, nil, termination)
    same(termination, "countTotal")
    same(equation, "countUnfold")
    invariant = product(top(), product(top(), product(top(), top())))
    branch = [:prod, :auto, :prod, :auto, :left, :refl]
    cases = Enum.map(block.keys, &{&1, branch})
    {:ok, induction} = Indexed.induction(block, invariant, cases)
    {:ok, {type, _, _}} = Wire.decode(induction)
    ^type = block.data
    {:ok, {_, {:arr, {:meet, ^type, _}, :bot}, _}} = Wire.decode(lean("indexNatural"))
    {:error, {:missing, _}} = Indexed.induction(block, invariant, tl(cases))

    tree =
      {:map, :input,
       {:branch, {:neg, {:or, nil, {:atom, "end"}}},
        {:pair, {:down, [:left]}, {:down, [:right, :left]}}, {:pure, nil}}}

    {:ok, total} = Recursion.structural(tree)
    {:ok, unfolding} = Recursion.unfolding(tree)
    :accepted = Recursion.verify(tree, Recursion.trees(), total)
    :rejected = Recursion.verify({:jump, :input}, Recursion.trees(), total)

    update = {:pair, {:thenDo, :first, :second}, {:pair, {:thenDo, :first, :first}, :second}}
    move = {:branch, {:pair, {:pair, :any, :any}, :any}, {:jump, update}, {:pure, :second}}
    {:error, :requires_proof} = Recursion.structural(move)
    {:ok, relation} = Recursion.unfolding(move)
    same(relation, "transferUnfold")
    inputs = elaborate(product(list(top()), top()))
    :accepted = Recursion.verify(move, inputs, lean("transfer"))
    :rejected = Recursion.verify({:jump, :input}, inputs, lean("transfer"))

    {:error, :requires_proof} = Recursion.structural({:down, []})
    {:ok, loop} = Recursion.unfolding({:jump, :input})
    :rejected = Recursion.verify({:jump, :input}, top(), loop)

    for json <- [termination, equation, induction, total, unfolding, relation, loop] do
      :accepted = Checker.check(json)
      IO.puts(json)
    end
  end
end

ProofSTT.IndexedTest.run()
