Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Wire
alias ProofSTT.Foundation.{Checker, Types}

# Compare a proof and its converted counterpart. The Elixir implementation
# calculates the exact target independently, then replays the converted steps.
for [source, target] <- IO.stream(:stdio, :line) |> Stream.chunk_every(2) do
  {:ok, {imports, {a, b, _}}} = Wire.decode_foundation(source)
  {:ok, {^imports, {x, y, _}} = out} = Wire.decode_foundation(target)
  ^x = Types.constant_body(a)
  ^y = Types.constant_body(b)
  true = Checker.valid?(out)
end

IO.puts("Constant-body translations agree and replay in Elixir.")
