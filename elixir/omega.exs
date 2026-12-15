Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{LevelProof, Omega, OmegaBridge, OmegaProof}

proof =
  case System.argv() do
    [] -> OmegaProof.identity()
    ["tower"] -> OmegaProof.each(:codes)
    ["rebox"] -> OmegaProof.rebox()
    ["direct"] -> OmegaBridge.direct(LevelProof.round_trip(2))
    ["quote"] -> OmegaBridge.quote_proof(LevelProof.cantor(0))
  end

text = ProofSTT.Wire.encode_omega(proof)
:accepted = Omega.check(text)
IO.puts(text)
