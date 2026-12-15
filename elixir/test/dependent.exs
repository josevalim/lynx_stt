Code.require_file("../load.exs", __DIR__)

defmodule ProofSTT.TermTest do
  import ProofSTT
  import ProofSTT.Term
  alias ProofSTT.{Checker, Dependent, Wire}

  defp examples do
    id = poly(fn a -> lam(a, fn x -> x end) end)
    a = atom("a")
    b = atom("b")
    either = union(a, b)
    tuple = pack(either, fn x -> id_type(x, a) end, a, refl(a))
    pair_type = dep_pair(either, fn x -> id_type(x, a) end)
    family = fn x -> product(x, nil) end
    space = dep_pair(top(), fn x -> x end)

    rebuild =
      lam(top(), fn x ->
        lam(x, fn y -> exact_name(pack(top(), fn z -> z end, x, y)) end)
      end)

    [
      {id, all(fn t -> pi(t, fn _ -> t end) end)},
      {specialize(id, a), pi(a, fn _ -> a end)},
      {app(specialize(id, either), a), either},
      {lam(a, fn x -> poly(fn _ -> x end) end), pi(a, fn _ -> all(fn _ -> a end) end)},
      {lam(a, fn x -> as(x, either) end), pi(a, fn _ -> either end)},
      {lam(either, fn x -> exact_name(x) end), pi(either, fn x -> x end)},
      {tuple, pair_type},
      {first(tuple), either},
      {second(tuple), :inferred},
      {pair_eta(tuple), :inferred},
      {lam(space, fn p -> eliminate(p, fn x -> x end, rebuild) end), pi(space, fn p -> p end)},
      {refl(a), id_type(a, a)},
      {symm(refl(a)), id_type(a, a)},
      {trans(refl(b), symm(refl(b))), id_type(b, b)},
      {congr(family, refl(a)), id_type(family.(a), family.(a))},
      {beta(lam(a, fn x -> x end), a), :inferred},
      {lam(a, fn x -> beta(lam(b, fn _ -> x end), b) end), :inferred},
      {first_beta(a, b), :inferred},
      {second_beta(a, b), :inferred},
      {poly(fn u ->
         poly(fn v ->
           lam(id_type(u, v), fn p ->
             lam(u, fn x ->
               transport(fn z -> z end, p, x)
             end)
           end)
         end)
       end),
       all(fn u -> all(fn v -> pi(id_type(u, v), fn _ -> pi(u, fn _ -> v end) end) end) end)},
      {poly(fn u ->
         poly(fn v ->
           lam(id_type(u, v), fn p ->
             j(fn y, w -> id_type(product(y, w), product(u, nil)) end, p, refl(product(u, nil)))
           end)
         end)
       end),
       all(fn u ->
         all(fn v ->
           pi(id_type(u, v), fn p ->
             id_type(product(v, p), product(u, nil))
           end)
         end)
       end)},
      {poly(fn r -> lam(dep_pair(top(), fn x -> fiber(r, x) end), fn p -> second(p) end) end),
       :inferred},
      {poly(fn r ->
         lam(pi(top(), fn x -> fiber(r, x) end), fn f -> lam(top(), fn x -> app(f, x) end) end)
       end),
       all(fn r ->
         f = pi(top(), fn x -> fiber(r, x) end)
         pi(f, fn _ -> f end)
       end)}
    ]
  end

  def run do
    for {{t, expected}, i} <- Enum.with_index(examples()) do
      case certify(t) do
        {:ok, e, a, json} ->
          if expected != :inferred and a != elaborate(expected),
            do: raise("wrong type in example #{i}")

          :accepted = Checker.check(json)
          {:ok, {l, r, _} = cert} = Wire.decode(json)
          true = l == top()
          if match?({:lam, _}, e), do: true = r == Dependent.typed(e, a)
          {:ok, ^cert} = Wire.decode(Wire.encode_shared(cert))
          IO.puts(json)

        error ->
          raise("failed to elaborate example #{i}, got #{inspect(error)}")
      end
    end

    for term <- [
          app(nil, nil),
          first(nil),
          second(refl(nil)),
          specialize(nil, nil),
          symm(nil),
          poly(fn t -> t end),
          app(lam(nil, fn x -> x end), atom("no")),
          pack(nil, fn x -> x end, nil, atom("bad")),
          trans(refl(nil), refl(atom("no"))),
          transport(fn x -> x end, refl(nil), atom("bad")),
          as(nil, bottom()),
          {:bound, make_ref()}
        ] do
      case certify(term) do
        {:error, _} -> :ok
        _ -> raise("ill-typed example accepted")
      end
    end
  end
end

ProofSTT.TermTest.run()
