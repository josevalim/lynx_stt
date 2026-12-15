Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

defmodule NativeExample do
  import ProofSTT.Foundation

  def proof([]) do
    ok = atom(:ok)

    tree =
      recursive(fn t ->
        union(ok, union(product(ok, t), arrow(product(ok, ok), t)))
      end)

    inclusion(identity(), tree)
  end

  def proof(["map"]) do
    ast = quote do: fn f -> fn xs -> Enum.map(xs, f) end end
    expected = all(fn a -> all(fn b -> total(total(a, b), total(list(a), list(b))) end) end)
    {:ok, ^expected, proof} = infer(ast)
    {:ok, proof}
  end

  def proof(["witness"]) do
    prove(all_types(fn a -> every(a, fn x -> exists(a, fn y -> same(x, y) end) end) end))
  end
end

{:ok, proof} = NativeExample.proof(System.argv())
IO.puts(proof)
