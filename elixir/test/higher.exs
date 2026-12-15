Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

defmodule HigherTest do
  import ProofSTT.Foundation.Higher
  alias ProofSTT.Foundation.Ranked
  alias ProofSTT.Wire

  defp value(t), do: elem(compile(t), 1)

  defp fixtures do
    n = num(5)
    m = num(2)
    b = equal(n, m)
    f = lam(:num, fn x -> lam(:prop, fn p -> implies(equal(x, num(5)), p) end) end)

    [
      value(n),
      value(plus(n, m)),
      value(times(n, m)),
      value(b),
      value(f),
      value(app(f, n)),
      statement(app(app(f, n), b)),
      value(forall(:num, fn x -> implies(absurd(), equal(x, num(3))) end))
    ]
  end

  defp rejects(f) do
    f.()
    raise "ill-typed formula was accepted"
  rescue
    ArgumentError -> :ok
  end

  def run do
    actual =
      Enum.map(fixtures(), fn t ->
        encoded = Wire.encode_levels({0, t, :bot, []})
        JSON.decode!(encoded)["lhs"]
      end)

    ^actual = IO.stream(:stdio, :line) |> Enum.map(&JSON.decode!/1)

    n = num(0)
    # A name from one builder cannot occur under an unrelated binder.
    {:lam, _, _, escaped} = lam(:num, fn x -> x end)
    rejects(fn -> compile(lam(:num, fn _ -> escaped end)) end)
    rejects(fn -> compile(app(n, n)) end)
    rejects(fn -> compile(app(lam(:prop, fn p -> p end), n)) end)
    rejects(fn -> compile(equal(n, absurd())) end)
    rejects(fn -> compile(plus(absurd(), n)) end)
    rejects(fn -> statement(n) end)
    rejects(fn -> statement(forall(:num, fn x -> x end)) end)
    rejects(fn -> statement(forall(:unknown, fn _ -> absurd() end)) end)
    true = Ranked.valid?(statement(induction_law()), [], 0)
    true = Ranked.valid?(statement(leibniz(predicate())), [], 0)
    IO.puts("The higher-order source compilers agree on #{length(actual)} terms.")
  end
end

HigherTest.run()
