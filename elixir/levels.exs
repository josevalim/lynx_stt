Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.LevelProof

# Every set of rank 2 can be recovered from its singleton box at rank 3.
IO.puts(LevelProof.export(LevelProof.round_trip(2)))
