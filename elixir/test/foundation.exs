Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

defmodule FoundationTest do
  alias ProofSTT.{Machine, Wire}
  alias ProofSTT.Foundation.{Behavior, Checker, Eliminate, Pointwise, Visibility}
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive

  @x {:var, 0}
  @id {:closure, @x, []}
  @bad {:closure, {:app, nil, @x}, []}
  @self {:app, @x, @x}
  @delta {:closure, @self, []}
  @forever {:closure, {:app, {:lam, @self}, {:lam, @self}}, []}

  defp examples do
    checker = Path.expand(".lake/build/bin/foundation")
    {names, 0} = System.cmd(checker, ["--list"])

    for name <- String.split(names) do
      {s, 0} = System.cmd(checker, ["--example", name])
      {:ok, c} = Wire.decode_foundation(s)
      true = JSON.decode!(s) == JSON.decode!(Wire.encode_foundation(c))
      {name, c}
    end
  end

  defp conversions(ex) do
    {_, {prior, _}} = List.keyfind(ex, "oldMap", 0)

    results =
      for {name, d} <- [{"wideDomain", :wide}, {"onlyNil", :nil_only}, {"emptyDomain", :empty}] do
        {_, {[], {l, r, proof} = claim}} = List.keyfind(ex, name, 0)
        :error = Eliminate.convert({[], {l, r, tl(proof)}})

        {:ok,
         {^prior,
          {{:lit, nil},
           {:meet, {:meet, _, {:neg, {:iUnion, {:meet, goal, {:neg, out}}, _}}}, _} = prop, _}} =
           result} =
          Eliminate.convert({prior, claim})

        {:meet, {:arr, a, _}, _} = goal
        ^out = Eliminate.target(d, a)
        ^prop = eqv(totality(a), out)
        true = Visibility.plain?(out)
        true = scoped?(out, 0)
        result
      end

    # In a valid derivation, a similar-looking but different premise
    # cannot serve as a domain certificate.
    s = squash(diff(truth(), truth()))
    shifted = {:iUnion, diff(truth(), truth()), top()}

    for x <- [s, shifted, eqv(@x, {:lit, nil}), top()] do
      :error = Eliminate.convert(bundle(x, x, [refl()]))
    end

    :error = Eliminate.convert(bundle(@x, :bot, [{:order, :bot}]))
    :error = Eliminate.convert(bundle(truth(), s, [{:order, :top}]))
    :error = Eliminate.convert(bundle(truth(), top(), [{:order, :top}]))
    :error = Eliminate.convert(bundle(:bot, :bot, [refl()], [{nil, :bot, [:refl]}]))
    results
  end

  defp generated do
    p = atom("α")
    pair = {:prod, truth(), p}
    value = {:lit, {:cons, nil, {:atom, "α"}}}
    psub = {:prod, p, :bot}
    nats = {:join, truth(), {:prod, truth(), @x}}
    t = {:join, p, {:iUnion, @x, {:prod, {:var, 1}, @x}}}
    # Negative occurrences in the domain of an arrow cancel a negation.
    u = {:all, {:arr, {:neg, {:var, 1}}, {:iUnion, @x, {:var, 2}}}}
    binding = {:iUnion, @x, {:all, {:prod, {:var, 2}, @x}}}
    closed = {:iUnion, p, {:all, {:prod, p, @x}}}
    {:ok, loop} = cycle(@delta, @delta, 1, 0, 2)
    {:ok, forever} = cycle(@forever, nil, 1, 2, 2)
    :error = cycle(@delta, @delta, 0, 0, 2)
    :error = cycle(@id, nil, 1, 0, 0)
    :error = recursive({:arr, @x, :bot})
    :error = corecursive({:iUnion, truth(), {:neg, {:var, 1}}})
    stream = total(truth(), @x)
    {:ok, nu_stream} = corecursive(stream)
    true = positive?(simulation_body())
    :timeout = observe(@bad, nil, 2)
    :timeout = observe(@delta, @delta, 22)
    :timeout = observe(@id, nil, 1)

    # Swap the free query and argument below both kinds of binder.
    ^binding = swap(swap(binding))

    {:all, {:iUnion, {:var, 2}, {:prod, {:var, 2}, {:var, 4}}}} =
      swap({:all, {:iUnion, {:var, 1}, {:prod, {:var, 3}, {:var, 4}}}})

    true = scoped?(Visibility.compile(closed), 0)
    true = Visibility.plain?(Visibility.compile(closed))

    proofs = [
      bundle(Visibility.compile(closed), closed, [{:call, :restore}]),
      bundle(:bot, Visibility.compile(:bot), [{:call, :expose}, {:order, :bot}]),
      Behavior.compare([], [nil]),
      Behavior.compare([@id, @forever], [@bad, @delta]),
      Behavior.productive([]),
      bundle(nu_stream, inst(stream, nu_stream), co_unroll(stream)),
      bundle(inst(stream, nu_stream), nu_stream, co_fold(stream)),
      bundle(truth(), nu(@x), coinduction(@x, truth(), inr(refl()))),
      bundle({:prod, truth(), truth()}, simulation(), [
        {:call, :context},
        literal(nil),
        literal(nil),
        refl()
      ]),
      bundle(truth(), inc(p, top()), reflect(p, top(), {:order, :top})),
      bundle(p, top(), read(p, top(), reflect(p, top(), {:order, :top}))),
      bundle(truth(), squash(p), union(p, literal({:atom, "α"}), refl(), refl())),
      bundle(truth(), single(pair), [
        {:order, {:paired, truth(), p}},
        literal(nil),
        literal({:atom, "α"})
      ]),
      bundle(value, pair, [{:order, :pairL}, refl()]),
      bundle(pair, value, [{:order, :pairR}, refl()]),
      bundle(pair, pair, [
        {:bind, :unpack},
        {:order, :prod},
        {:order, {:hyp, 3}},
        {:order, {:hyp, 1}}
      ]),
      bundle({:lit, @id}, {:neg, pair}, [{:order, :apart}]),
      bundle(p, {:neg, truth()}, [{:order, :apart}]),
      bundle(pair, {:neg, psub}, [{:order, {:prodApart, true}}, {:order, :apart}]),
      bundle(pair, {:neg, {:prod, :bot, truth()}}, [
        {:order, {:prodApart, false}},
        {:order, :apart}
      ]),
      bundle(p, top(), [{:bind, :value}, hyp(1) |> then(&trans(up(p), &1, {:order, :top}))]),
      bundle(p, ex(@x), [{:bind, {:exR, p}}, refl()]),
      bundle(ex(@x), top(), [{:bind, :exL}, {:order, :top}]),
      bundle(closed, closed, [{:order, {:schema, binding, binding, [p]}}, refl()]),
      bundle(top(), top(), [{:order, {:replace, {:neg, @x}, :bot, :bot}}, refl(), refl()]),
      bundle({:arr, top(), p}, {:arr, truth(), top()}, [
        {:call, :arr},
        {:order, :top},
        {:order, :top}
      ]),
      bundle(funs(), funs(), [{:call, :kind}]),
      bundle({:arr, p, p}, {:arr, {:join, p, p}, p}, [{:call, :partition}, refl(), refl()]),
      bundle({:meet, {:arr, p, p}, {:arr, p, p}}, {:arr, {:meet, p, p}, {:meet, p, p}}, [
        {:call, :overlap},
        refl()
      ]),
      bundle(mu(nats), top(), least(nats, top(), {:order, :top})),
      bundle(mu(t), inst(t, mu(t)), unroll(t)),
      bundle(inst(u, mu(u)), mu(u), fold(u)),
      bundle(mu(nats), top(), induction(nats, top(), {:order, :top})),
      safety(top(), top(), {:proven, @x}, [], [hyp(1)]),
      safety(top(), {:prod, truth(), top()}, {:cons, {:proven, nil}, {:proven, @x}}, [], [
        {:order, :prod},
        refl(),
        hyp(1)
      ]),
      safety(top(), top(), {:ascribe, {:proven, @x}, top()}, [], [refl(), hyp(1)]),
      safety(
        top(),
        {:join, truth(), p},
        {:ifNil, {:proven, @x}, {:proven, nil}, {:proven, {:atom, "α"}}},
        [],
        [refl(), hyp(0)]
      ),
      safety(top(), top(), {:app, {:proven, {:var, 1}}, {:proven, @x}, top()}, [@id], [
        refl(),
        {:call, :identity},
        hyp(1)
      ]),
      program(top(), {:var, 1}, [{:atom, "saved"}], []),
      program(top(), {:ascribe, @x, top()}, [], [{:order, :top}]),
      program(top(), {:ifNil, @x, nil, {:atom, "other"}}, [], [hyp(0)]),
      loop,
      forever
    ]

    programs = [
      @id,
      @bad,
      @delta,
      @forever,
      nil,
      {:atom, "f"},
      {:closure, {:var, 2}, []},
      {:closure, {:var, 1}, [{:atom, "saved"}]},
      {:closure, {:lam, {:var, 1}}, []},
      {:closure, {:ifNil, @x, {:atom, "yes"}, {:app, nil, nil}}, []},
      {:closure, {:cons, {:app, nil, nil}, @x}, []},
      {:closure, {:recList, nil, @x}, []},
      {:recList, nil, {:cons, {:var, 1}, @x}, []},
      {:recList, nil, {:app, nil, nil}, []}
    ]

    inputs = [
      nil,
      @delta,
      {:atom, "value"},
      {:cons, nil, nil},
      {:cons, @id, {:cons, @bad, nil}},
      {:cons, nil, @bad}
    ]

    observed = for f <- programs, x <- inputs, {:ok, b} <- [observe(f, x, 12)], do: b
    proofs ++ observed
  end

  defp corrupt(examples) do
    for {_, {cs, {a, b, steps}}} <- examples,
        edit <- [Enum.drop(steps, -1), steps ++ [refl()], []] do
      bundle(a, b, edit, cs)
    end
  end

  defp bad do
    n = truth()
    ok = atom("ok")

    [{:timeout, 1}, {:error, 3}]
    |> Enum.each(fn {r, n} ->
      ^r = Machine.run(n, {:call, @bad, nil})
    end)

    [
      bundle(n, :bot, [refl()]),
      bundle(n, Visibility.compile(n), [{:call, :expose}, refl()]),
      bundle(Visibility.compile(n), ok, [{:call, :restore}]),
      bundle(:bot, Visibility.compile(ok), [{:call, :expose}, {:order, :bot}]),
      bundle(totality(:bot), Visibility.compile(totality(:bot)), [{:call, :expose}]),
      bundle({:lit, @forever}, Visibility.compile({:lit, @forever}), [
        {:call, :expose},
        {:order, :top}
      ]),
      bundle(n, nu(:bot), coinduct(:bot, n, refl())),
      bundle({:arr, n, :bot}, {:arr, ok, :bot}, [
        {:call, :context},
        literal(nil),
        literal({:atom, "ok"}),
        refl()
      ]),
      bundle(funs(), {:arr, n, :bot}, [
        {:call, :context},
        literal(nil),
        literal(nil),
        {:order, :bot}
      ]),
      bundle({:prod, n, ok}, simulation(), [
        {:call, :context},
        literal(nil),
        literal({:atom, "ok"}),
        refl()
      ]),
      bundle({:prod, n, n}, :bot, [
        {:call, :context},
        literal(nil),
        literal(nil),
        refl()
      ]),
      bundle({:lit, {:cons, nil, nil}}, {:neg, {:prod, n, n}}, [{:order, :apart}]),
      bundle(ok, n, [{:bind, :unpack}, {:order, :top}]),
      bundle({:prod, ok, n}, {:prod, n, ok}, [
        {:bind, :unpack},
        {:order, :prod},
        {:order, {:hyp, 1}},
        {:order, {:hyp, 3}}
      ]),
      bundle(@x, @x, [refl()]),
      bundle({:iUnion, @x, n}, {:iUnion, @x, n}, [refl()]),
      bundle({:iUnion, n, {:var, 1}}, {:iUnion, n, {:var, 1}}, [refl()]),
      bundle(n, inc(n, :bot), [{:order, {:bool, 100}}]),
      bundle(n, squash(:bot), union(n, literal(nil), refl(), refl())),
      bundle(n, squash(top()), union(top(), literal(nil), refl(), refl())),
      bundle(top(), funs(), [{:call, :kind}]),
      bundle(n, total(:bot, :bot), [{:call, :kind}]),
      bundle(n, pi(:bot, :bot), [{:bind, :interR}, {:order, :bot}]),
      bundle(n, fails_at({:lit, @id}, n), [{:call, {:observe, 1, @id, nil, :error}}]),
      bundle(n, fails_at({:lit, @bad}, n), [{:call, {:observe, 2, @bad, nil, :error}}]),
      bundle(n, fails_at({:lit, @delta}, {:lit, @delta}), [
        {:call, {:observe, 32, @delta, @delta, :error}}
      ]),
      bundle(n, returns({:lit, @id}, n, n), [{:call, {:observe, 1, @id, nil, {:ok, nil}}}]),
      bundle(n, returns({:lit, @id}, n, ok), [
        {:call, {:observe, 2, @id, nil, {:ok, {:atom, "ok"}}}}
      ]),
      bundle(n, diverges_at({:lit, @delta}, {:lit, @delta}), [
        {:call, {:cycle, 1, 0, 0, @delta, @delta}}
      ]),
      bundle(n, diverges_at({:lit, @delta}, {:lit, @delta}), [
        {:call, {:cycle, 0, 0, 2, @delta, @delta}}
      ]),
      bundle(n, diverges_at({:lit, @id}, n), [{:call, {:cycle, 0, 0, 2, @id, nil}}]),
      bundle(n, diverges_at({:lit, @bad}, n), [{:call, {:cycle, 1, 0, 2, @bad, nil}}]),
      bundle(lam(@x), pi(top(), @x), [{:call, {:program, top(), nil}}, refl()]),
      bundle(lam({:var, 1}, [nil]), pi(top(), ok), [{:call, {:program, top(), {:var, 1}}}, refl()]),
      bundle(lam({:var, 1}), pi(top(), :bot), [
        {:call, {:program, top(), {:var, 1}}},
        refl(),
        refl()
      ]),
      # A recursive hypothesis cannot be used to call an arbitrary value or to
      # certify termination. A mismatch in code or captures invalidates it.
      safety(top(), :bot, {:again, {:proven, nil}, {:proven, @x}}, [], [refl(), refl(), hyp(1)]),
      safety(top(), :bot, {:again, {:proven, {:var, 1}}, {:proven, @x}}, [@bad], [
        refl(),
        refl(),
        hyp(1)
      ]),
      safety(top(), :bot, {:app, {:proven, nil}, {:proven, @x}, :bot}, [], [refl(), refl()]),
      bundle(lam(@x), {:arr, top(), :bot}, [{:call, {:safety, {:proven, nil}}}, refl()]),
      bundle(lam(@x), total(top(), top()), [{:call, {:safety, {:proven, @x}}}, hyp(1)]),
      bundle(n, :bot, [hyp(0)], [{nil, :bot, [:refl]}]),
      bundle(n, n, [refl()], [{nil, :bot, [:refl]}]),
      bundle(ok, n, [hyp(0)], [{nil, nil, [:refl]}])
    ]
  end

  defp malformed do
    base = JSON.decode!(export(bundle(truth(), truth(), [refl()])))

    bogus = [
      "truth",
      "nil",
      nil,
      true,
      123,
      %{"var" => %{"index" => -1}},
      %{"var" => %{"index" => 1.25}},
      %{"lit" => %{"value" => %{"closure" => %{"body" => "nil"}}}},
      %{"iUnion" => %{"domain" => "bot", "body" => "nil"}},
      %{"lit" => %{"value" => "nil", "extra" => 0}},
      %{"mu" => %{"body" => "bot"}}
    ]

    junk = [
      "refl",
      %{"order" => %{"rule" => "fold"}},
      %{"call" => %{"rule" => %{"safety" => %{"body" => "again"}}}},
      %{"bind" => %{"move" => "unionR"}},
      %{"call" => %{"rule" => %{"cycle" => %{"fuel" => 0}}}},
      %{"order" => %{"rule" => "refl", "extra" => 1}}
    ]

    [
      "{",
      "[]",
      "false",
      JSON.encode!(Map.put(base, "extra", true)),
      JSON.encode!(Map.delete(base, "prior")),
      JSON.encode!(Map.put(base, "prior", [%{}]))
    ] ++
      Enum.map(bogus, &JSON.encode!(put_in(base, ["main", "lhs"], &1))) ++
      Enum.map(junk, &JSON.encode!(put_in(base, ["main", "proof"], [&1])))
  end

  defp edits(bs) do
    for {_, {cs, {a, b, rs}}} <- bs,
        k <- Enum.uniq([0, 1, div(length(rs), 2), length(rs) - 1]),
        k < length(rs),
        edit <- [
          List.delete_at(rs, k),
          List.replace_at(rs, k, refl()),
          List.replace_at(rs, k, hyp(0))
        ],
        edit != rs do
      bundle(a, b, edit, cs)
    end
  end

  def run(dir) do
    ex = examples()
    relational = Pointwise.derive()
    {[], {a, b, steps}} = relational
    {"pointwiseMap", {[], {^a, ^b, _}}} = List.keyfind(ex, "pointwiseMap", 0)
    # Substituting a recursor that silently drops every head invalidates
    # the program derivation even though it terminates on finite lists.
    broken = bundle(lam({:recList, nil, @x}), b, steps)
    from_elixir = [relational | conversions(ex) ++ generated()]
    positive = Enum.map(ex, &elem(&1, 1)) ++ from_elixir
    negative = [broken | corrupt(ex) ++ bad()]
    invalid = malformed()
    variants = edits(ex)
    requests = Path.join(dir, "requests")
    expected = Path.join(dir, "expected")

    File.open!(requests, [:write], fn dst ->
      File.open!(expected, [:write], fn ans ->
        for {status, cases} <- [
              accepted: positive,
              rejected: negative,
              invalid: invalid,
              compare: variants
            ],
            {c, i} <- Enum.with_index(cases) do
          s = if is_binary(c), do: c, else: Wire.encode_foundation(c)
          result = Checker.check(s)

          if status != :compare and status != result,
            do: raise("case #{status} #{i} gave #{result}")

          IO.binwrite(dst, [s, "\n"])
          IO.puts(ans, result)
        end
      end)
    end)

    IO.puts(
      "Foundation: #{length(ex)} Lean and #{length(from_elixir)} Elixir proofs, #{length(negative)} rejected, #{length(invalid)} malformed, #{length(variants)} edits"
    )
  end
end

FoundationTest.run(hd(System.argv()))
