for part <- ~w(wire machine algebra annotation symbolic dependent checker) do
  Code.require_file("lib/proof_stt/#{part}.ex", __DIR__)
end

case ProofSTT.Checker.check(IO.read(:stdio, :eof)) do
  :accepted ->
    IO.puts("accepted")

  :rejected ->
    IO.puts("rejected")
    System.halt(1)

  :invalid ->
    IO.puts(:stderr, "invalid certificate format")
    System.halt(2)
end
