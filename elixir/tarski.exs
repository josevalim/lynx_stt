Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

defmodule TarskiExample do
  import ProofSTT.Foundation.Tarski

  def run do
    statement =
      case System.argv() do
        [] -> lam(universe(1), fn a -> lam(el(a), fn x -> x end) end)
        ["family"] -> lam(universe(0), fn a -> code(pi(el(a), fn _ -> el(a) end)) end)
        ["package"] -> forall(universe(0), fn a -> forall(el(a), fn x -> pack(x) end) end)
        ["unpack"] -> forall(sigma(universe(0), &el/1), fn p -> second(p) end)
        ["beta"] -> beta(lam(universe(0), fn a -> lam(el(a), fn x -> x end) end), code(top(0)))
      end

    IO.puts(export(statement))
  end
end

TarskiExample.run()
