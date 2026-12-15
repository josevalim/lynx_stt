Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

defmodule NativePrograms do
  import ProofSTT.Foundation
  alias ProofSTT.{Infer, Wire}
  alias ProofSTT.Foundation.Checker

  def generated do
    id = quote(do: fn x -> x end)
    twice = quote(do: fn f -> fn x -> f.(f.(x)) end end)
    compose = quote(do: fn f -> fn g -> fn x -> f.(g.(x)) end end end)
    dup = quote(do: fn x -> [x | x] end)
    branch = quote(do: fn x -> if x == [], do: :none, else: [x] end)
    map = quote(do: fn f -> fn xs -> Enum.map(xs, f) end end)
    map_type = all(fn a -> all(fn b -> total(total(a, b), total(list(a), list(b))) end) end)

    compose_type =
      all(fn b ->
        all(fn c ->
          all(fn a ->
            total(total(b, c), total(total(a, b), total(a, c)))
          end)
        end)
      end)

    none = empty_list()

    for {ast, spec} <- [
          {id, all(fn a -> total(a, a) end)},
          {twice, all(fn a -> total(total(a, a), total(a, a)) end)},
          {compose, compose_type},
          {dup, all(fn a -> total(a, product(a, a)) end)},
          {branch, all(fn a -> total(a, union(atom(:none), product(a, none))) end)},
          {map, map_type},
          {quote(do: fn x -> [x, x] end),
           all(fn a -> total(a, product(a, product(a, none))) end)},
          {quote(do: fn _ -> nil end), all(fn a -> total(a, atom(nil)) end)},
          {quote(do: fn x -> fn x -> x end end),
           all(fn a -> all(fn b -> total(a, total(b, b)) end) end)},
          {quote(do: fn x -> fn _ -> x end end),
           all(fn a -> all(fn b -> total(a, total(b, a)) end) end)},
          {quote(do: fn x -> Enum.map(x, fn y -> [y, y] end) end),
           all(fn a -> total(list(a), list(product(a, product(a, none)))) end)},
          {quote(do: fn f -> Enum.map([:a], f) end),
           all(fn a -> total(total(atom(:a), a), list(a)) end)}
        ] do
      case infer(ast) do
        {:ok, ^spec, json} ->
          {:ok, {:lam, body}} = Infer.erase(ast)
          {:ok, {[], {{:lit, {:closure, ^body, []}}, ^spec, _}}} = Wire.decode_foundation(json)
          :accepted = Checker.check(json)
          IO.puts(json)

        e ->
          raise "inference failed for #{Macro.to_string(ast)} with #{inspect(e, limit: 6)}"
      end
    end

    invoke = quote(do: fn f -> f.([]) end)

    for {ast, spec} <- [
          {map, map_type},
          {id, pi(top(), fn x -> x end)},
          {dup, pi(top(), fn x -> product(x, x) end)},
          {dup, arrow(top(), product(top(), top()))},
          {branch, arrow(top(), union(atom(:none), product(top(), none)))},
          {invoke, arrow(arrow(none, top()), top())},
          {invoke, total(total(none, top()), top())}
        ] do
      case verify(ast, spec) do
        {:ok, json} ->
          {:ok, {[], {_, ^spec, _}}} = Wire.decode_foundation(json)
          :accepted = Checker.check(json)
          IO.puts(json)

        e ->
          raise "verification failed for #{Macro.to_string(ast)} with #{inspect(e)}"
      end
    end
  end

  def negative do
    {:error, :infinite_type} = infer(quote(do: fn x -> x.(x) end))
    {:error, :expected_arrow} = infer(quote(do: fn x -> :ok.(x) end))
    {:error, :free_variable} = infer(quote(do: fn _ -> captured end))
    {:error, :unsupported} = infer(quote(do: fn x -> IO.puts(x) end))
    {:error, :unsupported} = verify(quote(do: fn x -> System.halt(x) end), top())
    {:error, :unsolved} = verify(quote(do: fn x -> x end), total(atom(:ok), empty_list()))

    {:error, :unsolved} =
      verify(quote(do: fn f -> f.([]) end), total(arrow(empty_list(), top()), top()))

    {:error, :unsolved} = verify(quote(do: fn x -> :bad.(x) end), arrow(top(), top()))
  end
end

NativePrograms.generated()
NativePrograms.negative()
