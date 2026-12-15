Code.require_file("load.exs", __DIR__)

ast = quote do: fn f -> fn xs -> Enum.map(xs, f) end end
{:ok, type, certificate} = ProofSTT.infer(ast)

contract =
  ProofSTT.all(fn a ->
    ProofSTT.all(fn b ->
      ProofSTT.arrow(ProofSTT.arrow(a, b), ProofSTT.arrow(ProofSTT.list(a), ProofSTT.list(b)))
    end)
  end)

^type = ProofSTT.elaborate(contract)
IO.puts(certificate)
