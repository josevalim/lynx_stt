Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{Higher, LevelProof}

proof =
  case System.argv() do
    [] -> LevelProof.higher_induction()
    ["leibniz"] -> LevelProof.leibniz(Higher.predicate())
    ["beta"] -> LevelProof.higher_beta(Higher.arrow(Higher.predicate(), :prop))
    ["eta"] -> LevelProof.higher_eta(Higher.predicate(), :prop)
    ["powersets"] -> LevelProof.powersets(1)
    ["package"] -> LevelProof.unpack(0)
  end

IO.puts(LevelProof.export(proof))
