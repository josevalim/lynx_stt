Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{Behavior, Derive}

Behavior.compare([], [nil]) |> Derive.export() |> IO.puts()
