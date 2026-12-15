for part <-
      ~w(wire machine algebra annotation symbolic dependent checker search infer
  foundation/types foundation/visibility foundation/cycle foundation/plan foundation/safety foundation/checker foundation/derive foundation/eliminate foundation/behavior foundation/search foundation/program foundation/syntax
  foundation/ranked foundation/calculation foundation/levels foundation/higher foundation/level_proof foundation/tarski foundation/recursor foundation/pointwise
  foundation/omega_types foundation/omega_bridge foundation/omega_reduction foundation/omega foundation/omega_proof
  foundation/universe_types foundation/universe_strata foundation/universe_program foundation/quotients foundation/indexed foundation/universe_bridge foundation/universe_truth foundation/universe_reduction foundation/universes foundation/universe_proof foundation/vectors foundation/calculus) do
  Code.require_file("#{part}.ex", __DIR__)
end
