Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{Calculus, UniverseProof, UniverseBridge, OmegaProof, Vectors}

proof =
  case System.argv() do
    [] -> UniverseProof.identity()
    ["vector"] -> Vectors.beta()
    ["quotient"] -> UniverseProof.quotient(:beta)
    ["prop"] -> Calculus.prop_sort()
    ["refl"] -> Calculus.reflexive()
    ["point"] -> Calculus.point({:atom, "ok"})
    ["copy"] -> UniverseProof.copy()
    ["reflect"] -> UniverseProof.reflect_copy()
    ["interpret"] -> UniverseProof.read_in({:all, {:box, {:var, 0}}})
    ["layers"] -> UniverseProof.all_layers()
    ["cutoff"] -> UniverseProof.relative(:cut)
    ["room"] -> UniverseProof.relative(:room)
    ["lift"] -> UniverseProof.lift_domain()
    ["diagonal"] -> UniverseProof.diagonal()
    ["space"] -> UniverseProof.space()
    ["trees"] -> UniverseProof.trees()
    ["induction"] -> UniverseProof.tree_induction()
    ["root"] -> UniverseProof.root_function()
    ["compute"] -> UniverseProof.compute()
    ["beta"] -> UniverseProof.beta()
    ["direct"] -> UniverseBridge.direct(OmegaProof.identity())
    ["quote"] -> UniverseBridge.quote_proof(OmegaProof.identity())
  end

IO.puts(UniverseProof.export(proof))
