for part <- ~w(wire machine algebra annotation symbolic dependent checker search infer derive) do
  Code.require_file("lib/proof_stt/#{part}.ex", __DIR__)
end

Code.require_file("lib/proof_stt.ex", __DIR__)

for part <- ~w(term recursion indexed) do
  Code.require_file("lib/proof_stt/#{part}.ex", __DIR__)
end
