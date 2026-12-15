Code.require_file("../load.exs", __DIR__)

defmodule FunctionTests do
  import ProofSTT
  alias ProofSTT.{Checker, Wire}

  def generated do
    id = quote(do: fn x -> x end)
    twice = quote(do: fn f -> fn x -> f.(f.(x)) end end)
    compose = quote(do: fn f -> fn g -> fn x -> f.(g.(x)) end end end)
    dup = quote(do: fn x -> [x | x] end)
    branch = quote(do: fn x -> if x == [], do: :none, else: [x] end)
    map = quote(do: fn f -> fn xs -> Enum.map(xs, f) end end)

    map_type = all(fn a -> all(fn b -> arrow(arrow(a, b), arrow(list(a), list(b))) end) end)

    compose_type =
      all(fn b ->
        all(fn c ->
          all(fn a ->
            arrow(arrow(b, c), arrow(arrow(a, b), arrow(a, c)))
          end)
        end)
      end)

    overload =
      intersection(
        arrow(nil, atom("none")),
        arrow(complement(nil), product(complement(nil), nil))
      )

    samples = [
      {id, all(fn a -> arrow(a, a) end)},
      {twice, all(fn a -> arrow(arrow(a, a), arrow(a, a)) end)},
      {compose, compose_type},
      {dup, all(fn a -> arrow(a, product(a, a)) end)},
      {branch, all(fn a -> arrow(a, union(atom("none"), product(a, nil))) end)},
      {map, map_type},
      {quote(do: fn x -> [x, x] end), all(fn a -> arrow(a, product(a, product(a, nil))) end)},
      {quote(do: fn _ -> nil end), all(fn a -> arrow(a, atom("nil")) end)},
      {quote(do: fn x -> fn x -> x end end),
       all(fn a -> all(fn b -> arrow(a, arrow(b, b)) end) end)},
      {quote(do: fn a -> fn _ -> a end end),
       all(fn a -> all(fn b -> arrow(a, arrow(b, a)) end) end)},
      {quote(do: fn x -> Enum.map(x, fn y -> [y, y] end) end),
       all(fn a -> arrow(list(a), list(product(a, product(a, nil)))) end)},
      {quote(do: fn f -> Enum.map([:a], f) end),
       all(fn a -> arrow(arrow(atom("a"), a), list(a)) end)}
    ]

    for {ast, expected} <- samples do
      t = elaborate(expected)
      {:ok, ^t, json} = infer(ast)
      {:ok, {_, ^t, _}} = Wire.decode(json)
      :accepted = Checker.check(json)
      IO.puts(json)
    end

    for {ast, expected} <- [
          {id, pi(top(), fn x -> x end)},
          {dup, pi(top(), fn x -> product(x, x) end)},
          {id, arrow(atom("ok"), union(nil, atom("ok")))},
          {branch, overload},
          {branch, arrow(atom("ok"), product(atom("ok"), nil))},
          {map, map_type},
          {compose, compose_type}
        ] do
      t = elaborate(expected)
      {:ok, json} = verify(ast, expected)
      {:ok, {_, ^t, _}} = Wire.decode(json)
      :accepted = Checker.check(json)
      IO.puts(json)
    end
  end

  def negative do
    {:error, :infinite_type} = infer(quote(do: fn x -> x.(x) end))
    {:error, :expected_arrow} = infer(quote(do: fn x -> :ok.(x) end))
    {:error, :free_variable} = infer(quote(do: fn _ -> captured end))
    {:error, :unsupported} = infer(quote(do: fn a, b -> a.(b) end))
    {:error, :unsupported} = infer(quote(do: fn x -> IO.puts(x) end))
    {:error, :unsupported} = infer(quote(do: fn x -> System.halt(x) end))
    {:error, :unsupported} = infer(quote(do: fn [x] -> x end))
    {:error, :unsolved} = verify(quote(do: fn x -> x end), arrow(atom("ok"), nil))

    {:error, :unsolved} =
      verify(
        quote(do: fn x -> if x == [], do: :a, else: :b end),
        arrow(nil, atom("b"))
      )
  end
end

FunctionTests.generated()
FunctionTests.negative()
