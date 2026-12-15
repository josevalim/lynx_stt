Code.require_file("load.exs", __DIR__)

defmodule Example do
  import ProofSTT

  def certificate do
    claim =
      all(fn a ->
        all(fn b ->
          implies(subtype(a, b), subtype(list(a), list(b)))
        end)
      end)

    {:ok, certificate} = prove(claim)
    certificate
  end
end

IO.puts(Example.certificate())
