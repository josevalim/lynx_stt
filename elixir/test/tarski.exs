defmodule TarskiTest do
  import ProofSTT.Foundation.Tarski
  alias ProofSTT.Foundation.Ranked, as: R

  defp identity(i), do: lam(universe(i), fn a -> lam(el(a), fn x -> x end) end)
  defp family(i), do: lam(universe(i), fn a -> code(pi(el(a), fn _ -> el(a) end)) end)
  defp package(i), do: forall(universe(i), fn a -> forall(el(a), fn x -> pack(x) end) end)

  defp rejects(f) do
    f.()
    raise "ill-typed dependent expression was accepted"
  rescue
    ArgumentError -> :ok
  end

  defp failures do
    empty = literal(nil)
    {:lam, _, _, escaped} = lam(universe(1), fn x -> x end)

    for t <- [
          escaped,
          lam(universe(1), fn _ -> escaped end),
          code(el(empty)),
          code(arrow(universe(0), universe(0))),
          code(join(universe(0), top(2))),
          app(identity(1), code(top(0))),
          app(code(top(0)), empty),
          app(app(identity(0), code(empty)), empty),
          pair(code(empty), &el/1, empty),
          convert(empty, decode(empty)),
          convert(empty, refl(bot(0))),
          convert(empty, empty),
          first(empty),
          second(code(top(0))),
          lift(empty, -1),
          beta(code(top(0)), empty),
          code(pi(top(0), &el/1)),
          code(universe(-1))
        ],
        do: rejects(fn -> certificate(t) end)

    :ok
  end

  def generated(lean) do
    :ok = failures()

    for expr <- [identity(1), family(0), package(0)] do
      true = certificate(expr) in lean
    end

    z = literal(nil)
    a = code(z)
    id = identity(0)
    g = app(id, a)
    x = convert(z, symm(decode(z)))
    y = app(g, x)
    {0, _, type} = infer(y)
    true = type == R.decode_set(0, R.box(R.truth()))
    {0, _, {:lit, nil}} = infer(convert(y, decode(z)))
    {3, _, t} = infer(identity(1))
    {3, ^t} = expand(pi(universe(1), fn s -> pi(el(s), fn _ -> el(s) end) end))

    laws =
      for i <- 0..2,
          expr <- [
            identity(i),
            family(i),
            package(i),
            code(universe(i)),
            code(power(universe(i))),
            code(sigma(universe(i), &el/1)),
            code(union(universe(i), &el/1)),
            code(pi(universe(i), fn s -> power(el(s)) end)),
            forall(sigma(universe(i), &el/1), fn p -> first(p) end),
            forall(sigma(universe(i), &el/1), fn p -> second(p) end),
            forall(universe(i), fn t -> forall(el(t), fn _ -> t end) end),
            lam(universe(i), fn t -> lift(t, 2) end),
            app(identity(i), code(top(i))),
            beta(identity(i), code(top(i))),
            eta(identity(i))
          ],
          do: certificate(expr)

    laws ++
      Enum.map(
        [
          z,
          a,
          g,
          x,
          y,
          convert(y, decode(z)),
          pack(z),
          first(pack(z)),
          second(pack(z)),
          pair(a, &el/1, x),
          app(lam(z, fn v -> code(point(v)) end), z),
          code(point(x)),
          lam(universe(0), fn b -> lam(el(b), fn u -> lam(el(b), fn _ -> u end) end) end),
          code(arrow(top(0), bot(0))),
          code(meet(universe(1), neg(bot(2)))),
          code(equal(power(top(0)), universe(0))),
          code(promote(top(1), 3)),
          lift(z, 0),
          lift(z, 3),
          beta(lam(z, fn v -> code(point(v)) end), z),
          eta(g)
        ],
        &certificate/1
      )
  end
end
