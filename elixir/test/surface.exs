Code.require_file("../load.exs", __DIR__)

defmodule SurfaceTests do
  import ProofSTT

  def generated do
    terms = [
      {atom("a"), complement(atom("b"))},
      {product(atom("ok"), top()), complement(product(atom("error"), top()))},
      {intersection(arrow(top(), atom("ok")), arrow(nil, top())),
       arrow(intersection(top(), nil), intersection(atom("ok"), top()))},
      {intersection(arrow(nil, top()), arrow(atom("ok"), top())),
       arrow(union(nil, atom("ok")), top())},
      {identity(), pi(top(), fn x -> x end)},
      {identity(), all(fn a -> arrow(a, a) end)},
      {atom("a"), complement(complement(atom("a")))},
      {top(),
       all(fn a -> all(fn b -> implies(subtype(a, b), subtype(list(a), list(b))) end) end)},
      {top(), all_prop(fn p -> all_prop(fn q -> implies(p, implies(q, p)) end) end)},
      {top(),
       all(fn a ->
         equal(intersection(a, union(a, complement(a))), a)
       end)},
      {top(),
       all(fn a -> all(fn b -> implies(subtype(a, b), subtype(arrow(b, a), arrow(a, b))) end) end)},
      {top(),
       all(fn a ->
         all(fn b -> implies(subtype(a, b), subtype(product(a, a), product(b, b))) end)
       end)}
    ]

    for {a, b} <- terms do
      {:ok, json} = inclusion(a, b)
      :accepted = ProofSTT.Checker.check(json)
      IO.puts(json)
    end
  end

  def negative do
    {:error, :search_limit} = ProofSTT.Search.prove(top(), bottom(), 10, 0)
    {:error, :unsolved} = ProofSTT.Search.prove(top(), bottom(), 0, 100)
    {:error, :unbound_variable} = ProofSTT.Search.prove({:var, 0}, top())

    {:error, :unsolved} = inclusion(top(), bottom())
    {:error, :unsolved} = inclusion(atom("x"), atom("y"))
    {:error, :unsolved} = prove(all(fn a -> all(fn b -> subtype(a, b) end) end))

    try do
      elaborate(recursive(fn t -> arrow(t, bottom()) end))
      raise "negative recursion accepted"
    rescue
      ArgumentError -> :ok
    end

    # Inner binder shifts the outer type variable. Other domains in
    # the binder refer to the unshifted environment.
    actual = elaborate(all(fn a -> pi(a, fn x -> product(a, x) end) end))
    expected = {:all, ProofSTT.Algebra.pi({:var, 0}, {:prod, {:var, 1}, {:var, 0}})}
    ^expected = actual
  end
end

SurfaceTests.generated()
SurfaceTests.negative()
