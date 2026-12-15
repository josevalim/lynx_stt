Code.require_file("load.exs", __DIR__)

defmodule Witness do
  import ProofSTT
  import ProofSTT.Term

  def certificate do
    # For every type A, return the value x with evidence that it is x.
    witness =
      poly(fn a ->
        lam(a, fn x ->
          pack(a, fn y -> id_type(y, x) end, x, refl(x))
        end)
      end)

    spec = all(fn a -> pi(a, fn x -> dep_pair(a, fn y -> id_type(y, x) end) end) end)
    expected = elaborate(spec)
    {:ok, {:lam, {:cons, {:var, 0}, {:cons, nil, nil}}}, ^expected, json} = certify(witness)
    json
  end
end

IO.puts(Witness.certificate())
