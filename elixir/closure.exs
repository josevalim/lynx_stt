Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

defmodule RecursiveIdentity do
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive

  def proof do
    ok = atom("ok")
    arg = {:prod, ok, ok}
    x = {:var, 0}
    body = {:join, ok, {:join, {:prod, ok, x}, {:arr, arg, x}}}
    {:ok, tree} = recursive(body)
    step = inst(body, tree)

    base = trans(step, inl(refl()), fold(body))
    pair = trans(step, inr(inl([{:order, :prod}, refl(), base])), fold(body))
    arrow = trans(step, inr(inr(refl())), fold(body))
    proof = trans({:arr, arg, tree}, [{:call, :identity}, pair], arrow)

    bundle(lam(x), tree, proof) |> export() |> IO.puts()
  end
end

RecursiveIdentity.proof()
