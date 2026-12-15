Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

defmodule NativeTests do
  import ProofSTT.Foundation
  alias ProofSTT.Foundation.{Checker, Types}

  def generated do
    id = identity()
    none = empty_list()
    ok = atom(:ok)
    pair = product(ok, ok)
    tree = recursive(fn t -> union(ok, union(product(ok, t), arrow(pair, t))) end)
    twice = closure({:cons, {:var, 0}, {:var, 0}})
    bad = closure({:app, nil, {:var, 0}})

    for {label, a, b} <- [
          {:boolean, ok, complement(none)},
          {:ordinary, id, all(fn a -> arrow(a, a) end)},
          {:total, id, all(fn a -> total(a, a) end)},
          {:dependent, id, all(fn a -> pi(a, fn x -> x end) end)},
          {:copy, twice, pi(top(), fn x -> product(x, x) end)},
          {:constant, closure(nil), pi(top(), fn _ -> none end)},
          {:captured, closure({:var, 1}, [{:atom, "ok"}]), total(top(), ok)},
          {:branch, closure({:ifNil, {:var, 0}, nil, {:atom, "ok"}}),
           total(top(), union(none, ok))},
          {:inhabited, truth(), inhabited(ok)},
          {:membership, truth(), member(ok, union(none, ok))},
          {:conditional, ok, when_true(subtype(ok, top()), ok)},
          {:exists, truth(),
           all_types(fn a -> every(a, fn x -> exists(a, fn y -> same(x, y) end) end) end)},
          {:forall, truth(), all_types(fn a -> implies(a, a) end)},
          {:prop, truth(),
           all_types(fn p -> all_types(fn q -> implies(p, implies(q, p)) end) end)},
          {:assume, truth(),
           all_types(fn a ->
             all_types(fn b ->
               implies(subtype(a, b), subtype(arrow(b, a), arrow(a, b)))
             end)
           end)},
          {:list, truth(),
           all_types(fn a ->
             all_types(fn b ->
               implies(subtype(a, b), subtype(list(a), list(b)))
             end)
           end)},
          {:sigma, product(ok, ok), sigma(top(), fn x -> x end)},
          {:identity_recursive, id, tree},
          {:arrow_recursive, arrow(pair, tree), tree},
          {:positive, none,
           recursive(fn x -> union(none, indexed_union(x, fn y -> product(y, x) end)) end)},
          {:evaluation, truth(), returns(id, ok, ok)},
          {:failure, truth(), fails_at(bad, ok)}
        ] do
      case inclusion(a, b) do
        {:ok, json} ->
          :accepted = Checker.check(json)
          IO.puts(json)

        error ->
          raise "failed on #{inspect(label)} with #{inspect(error)}"
      end
    end

    {:ok, json} = inclusion(ok, union(ok, none), steps: [{:order, :inl}, :auto])
    IO.puts(json)
  end

  def boundaries do
    actual =
      all(fn a ->
        indexed_union(a, fn x ->
          all(fn b -> product(a, product(x, b)) end)
        end)
      end)

    {:all, {:iUnion, {:var, 0}, {:all, {:prod, {:var, 2}, {:prod, {:var, 1}, {:var, 0}}}}}} =
      actual

    shifted = all(fn a -> pi(a, fn x -> product(a, x) end) end)
    {:all, body} = shifted
    ^body = Types.pi({:var, 0}, {:prod, {:var, 1}, {:var, 0}})

    try do
      recursive(fn t -> indexed_union(top(), fn _ -> complement(t) end) end)
      raise "negative recurrence accepted"
    rescue
      ArgumentError -> :ok
    end

    {:error, :unbound_variable} = inclusion({:var, 0}, top())
    {:error, :unbound_variable} = inclusion({:name, make_ref()}, top())
    {:error, :unbound_variable} = inclusion({:var, -1}, top())
    {:error, :unsolved} = inclusion(top(), bottom())
    {:error, :unsolved} = inclusion(atom(:x), atom(:y))
    {:error, :unsolved} = inclusion(identity(), top(), depth: 0)
    {:error, :search_limit} = inclusion(identity(), top(), nodes: 0)
    {:error, :unsolved} = inclusion(empty_list(), total(bottom(), top()))
    {:error, :unsolved} = prove(returns(identity(), atom(:x), atom(:y)))
    {:error, :unsolved} = prove(fails_at(identity(), atom(:x)))
  end
end

NativeTests.generated()
NativeTests.boundaries()
