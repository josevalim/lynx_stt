Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

defmodule Growing do
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive

  def proof do
    # grow(x) calls grow([[] | x]). The generator recovers grow by
    # self-application. The argument is different at every recursive call.
    x = {:var, 0}
    g = {:var, 1}
    body = {:app, {:app, g, g}, {:cons, nil, x}}
    gen = {:closure, {:lam, body}, []}
    grow = {:closure, body, [gen]}
    plan = {:again, {:proven, {:app, g, g, {:lit, grow}}}, {:cons, {:proven, nil}, {:proven, x}}}

    # gen(gen) returns grow. Verify that observation with a finite, positive budget.
    establish =
      read(
        {:lit, gen},
        total({:lit, gen}, {:lit, grow}),
        {:call, {:observe, 2, gen, gen, {:ok, grow}}}
      )

    # A proof of Top → Bottom certifies divergence at every input.
    safety(top(), :bot, plan, [gen], [refl(), refl(), {:order, :top}, establish])
    |> export()
    |> IO.puts()
  end
end

Growing.proof()
