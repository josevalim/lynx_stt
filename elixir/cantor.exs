Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.LevelProof

# The witness is the subset of elements missing from their own rows.
IO.puts(LevelProof.export(LevelProof.cantor(1)))
