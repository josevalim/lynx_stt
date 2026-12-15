Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{Derive, Pointwise}

Pointwise.derive() |> Derive.export() |> IO.puts()
