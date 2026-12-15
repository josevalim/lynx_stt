Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{Calculus, Vectors}
alias ProofSTT.Wire

# The point [] is given a type which requires a type-level β reduction.
a = {:singleton, nil}
x = {:point, nil}
id = {:lam, 2, {:sort, 1}, {:var, 0}}
alias_type = {:apply, 2, id, a}
goal = {:typed, x, alias_type}
form = {:form, alias_type, 1}

case System.argv() do
  [] ->
    IO.puts(Wire.query(1, 24, goal))

  ["vector"] ->
    {claim, equation} = Vectors.conversion()
    IO.puts(Wire.query(0, 8, claim, [equation]))

  ["check-vector"] ->
    {claim, _} = Vectors.conversion()
    true = Calculus.proves?(IO.read(:stdio, :eof), 0, claim)
    IO.puts("accepted")

  ["check"] ->
    true = Calculus.proves?(IO.read(:stdio, :eof), 1, goal)
    IO.puts("accepted")

  ["check-type"] ->
    true = Calculus.proves?(IO.read(:stdio, :eof), 1, form)
    IO.puts("accepted")
end
