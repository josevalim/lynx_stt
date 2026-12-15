Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

defmodule OmegaTest do
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Omega, LevelProof, OmegaBridge, OmegaReduction}
  import ProofSTT.Foundation.OmegaProof
  import ProofSTT.Foundation.OmegaTypes

  import ProofSTT.Foundation.Types,
    only: [inc: 2, eqv: 2, imp: 2, inst: 2, inter: 2, ex: 1, single: 1]

  @truth {:lit, nil}
  @x {:var, 0}
  @top {:neg, :bot}
  @refl {:order, :refl}
  @great {:order, :top}
  @first {:order, :left}
  @one {:order, {:literal, nil}}

  defp examples do
    checker = Path.expand(".lake/build/bin/foundation")
    {names, 0} = System.cmd(checker, ["--list", "--omega"])

    for name <- String.split(names) do
      {s, 0} = System.cmd(checker, ["--example", name, "--omega"])
      {:ok, c} = Wire.decode_omega(s)
      true = JSON.decode!(s) == JSON.decode!(Wire.encode_omega(c))
      c
    end
  end

  defp laws do
    x = @x

    [identity(), rebox(), fixed(ladder(x))] ++
      Enum.map([:successor, :stepUp, :region, :codes, :distinct], &each/1) ++
      Enum.map(
        [{:boxed, x}, {:lower, x}, {:openBox, x}, {:boundedSigma, x, x}, {:boundedPi, x, x}],
        &each_set/1
      )
  end

  defp small do
    a = @truth
    b = {:lit, {:atom, "b"}}
    p = {:prod, a, b}
    q = {:lit, {:cons, nil, {:atom, "b"}}}
    t = {:box, a}
    u = {:box, {:meet, a, @top}}
    r = {:all, {:prod, {:box, @x}, {:var, 1}}}
    v = {:iUnion, t, {:box, @x}}
    z = {:meet, a, @top}

    [
      proof({:prod, a, t}, {:prod, a, t}, [
        {:bind, :unpack},
        {:order, :prod},
        {:order, {:hyp, 3}},
        {:order, {:hyp, 1}}
      ]),
      proof(a, {:neg, p}, [{:order, :apart}]),
      proof(t, t, [{:bind, :value}, {:order, {:hyp, 1}}]),
      proof(t, @top, [{:order, {:cut, t, @top}}, @great, {:order, {:hyp, 0}}]),
      proof(t, @top, [{:order, {:split, t, @top}}, {:order, {:hyp, 0}}, @great]),
      proof(u, t, [{:derived, :box}, @first, @refl, {:order, :both}, @refl, @great]),
      proof(inst(r, z), inst(r, a), [
        {:order, {:replace, r, z, a}},
        @first,
        @refl,
        {:order, :both},
        @refl,
        @great
      ]),
      proof({:neg, @top}, {:neg, t}, [{:order, :neg}, @great]),
      proof({:neg, @top}, :bot, [{:order, :exclude}, @refl]),
      proof({:arr, @top, a}, {:arr, u, @top}, [{:order, :arr}, @great, @great]),
      proof({:prod, a, t}, {:prod, @top, @top}, [{:order, :prod}, @great, @great]),
      proof({:join, t, u}, @top, [{:order, :casesOf}, @great, @great]),
      proof(u, {:join, t, u}, [{:order, :inr}, @refl]),
      proof(u, {:join, u, t}, [{:order, :inl}, @refl]),
      proof(a, {:neg, b}, [{:order, :disjoint}, {:order, :apart}]),
      proof(p, {:neg, {:prod, b, t}}, [{:order, {:prodApart, true}}, {:order, :apart}]),
      proof(p, q, [{:order, :pairR}, @refl]),
      proof(q, p, [{:order, :pairL}, @refl]),
      proof(a, single(p), [{:order, {:paired, a, b}}, @one, {:order, {:literal, {:atom, "b"}}}]),
      proof(a, a, [{:order, :unique}, @one, @one, @refl]),
      proof(a, a, [{:derived, :external}, {:derived, {:internal, a, a}}, @refl]),
      proof(a, imp(inc(t, u), inc(t, u)), [
        {:derived, {:assume, t, u, inc(t, u)}},
        {:derived, {:internal, t, u}},
        {:order, {:hyp, 0}}
      ]),
      proof(a, {:all, a}, [{:bind, :allR}, @refl]),
      proof({:all, a}, a, [{:bind, {:allL, t}}, @refl]),
      proof(a, ex(a), [{:bind, {:exR, t}}, @refl]),
      proof(ex(a), a, [{:bind, :exL}, @refl]),
      proof(inter(a, t), t, [{:bind, {:interL, a}}, @one, @refl, @refl]),
      proof(t, inter(a, t), [{:bind, :interR}, @refl]),
      proof(v, v, [{:bind, :unionMono}, @refl, @refl]),
      proof(v, @top, [{:bind, :unionL}, @great]),
      proof(t, {:iUnion, a, {:box, @x}}, [{:bind, {:unionR, a}}, @one, @refl, @refl]),
      fixed({:join, a, {:prod, {:box, t}, @x}}),
      fixed({:neg, {:neg, @x}}),
      fixed({:arr, {:neg, @x}, @x}),
      fixed({:box, {:all, @x}})
    ]
  end

  defp bridges do
    a = @truth
    x = {:box, a}
    v = {:lit, {:closure, {:var, 0}, [{:atom, "captured"}]}}
    t = {:iUnion, 1, x, {:arr, v, {:neg, :bot}}}

    for c <- [
          {0, t, t, [@refl]},
          {1, {:all, 0, {:box, @x}}, {:all, 0, {:box, @x}}, [@refl]},
          {0, {:join, :bot, {:meet, a, {:prod, a, v}}}, @top, [@great]},
          LevelProof.cantor(0),
          LevelProof.round_trip(3),
          LevelProof.polymorphic(1)
        ],
        f <- [&OmegaBridge.direct/1, &OmegaBridge.quote_proof/1],
        do: f.(c)
  end

  defp wrong_bridges do
    c = {0, :bot, :bot, [@refl]}
    # A true conclusion with the lower proof removed still fails.
    deleted = {0, :bot, :bot, []}
    badref = {[], {0, @x, @x, [@refl]}}
    huge = Wire.pack_levels({1_000_000_000, :bot, :bot, [@refl]})

    for {a, b, [{:bridge, {k, _}}]} <- [OmegaBridge.direct(c), OmegaBridge.quote_proof(c)],
        p <- [Wire.pack_levels(deleted), badref, huge],
        do: {a, b, [{:bridge, {k, p}}]}
  end

  defp presentations do
    for {a, b, _} = c <- small(), convert <- [:hide, :back] do
      {x, y, rs} = d = OmegaReduction.hide(c)
      true = OmegaReduction.plain?(x) and OmegaReduction.plain?(y)
      if convert == :hide, do: d, else: OmegaReduction.restore(a, b, rs)
    end
  end

  defp negative do
    x = {:box, @truth}
    mixed = {:prod, @truth, x}
    false = positive?({:neg, @x})
    false = positive?({:box, @x})
    false = positive?({:arr, @x, :bot})
    false = positive?({:iUnion, @truth, {:neg, {:var, 1}}})
    false = positive?({:all, {:box, {:var, 1}}})
    {a, b, [{:bridge, {:quote, p}}]} = OmegaBridge.quote_proof({0, :bot, :bot, [@refl]})
    wrong = {:lit, {:cons, nil, {:atom, "junk"}}}
    j = {:lit, {:atom, "not-a-number"}}
    {q, []} = Omega.universe(j, :codes)

    # The presentation rule clears the local hypotheses. Retaining them
    # would let a proof use a distinguished leaf before and after relabeling.
    qbad = OmegaReduction.query(@truth, :bot)

    wrong_bridges() ++
      [
        proof(wrong, {:neg, {:prod, @top, @top}}, [{:order, :apart}]),
        proof(mixed, {:prod, x, @truth}, [
          {:bind, :unpack},
          {:order, :prod},
          {:order, {:hyp, 1}},
          {:order, {:hyp, 3}}
        ]),
        OmegaReduction.hide({@truth, :bot, [@refl]}),
        OmegaReduction.restore(@truth, :bot, [@refl]),
        proof(@truth, imp(inc(@truth, :bot), qbad), [
          {:derived, {:assume, @truth, :bot, qbad}},
          {:presentation, {:hide, @truth, :bot}},
          {:order, {:hyp, 0}}
        ]),
        proof(@truth, OmegaReduction.query(x, x), [{:presentation, {:hide, :bot, :bot}}, @refl])
      ] ++
      [
        proof(a, b, []),
        proof(a, @top, [{:bridge, {:quote, p}}]),
        proof(wrong, b, [{:bridge, {:quote, p}}]),
        proof(@truth, q, [
          {:universe, j, :codes},
          {:order, :both},
          {:order, {:literal, {:atom, "not-a-number"}}},
          {:derived, {:internal, j, numbers()}},
          :numeral
        ]),
        proof(x, x, [{:derived, :unbox}, @great, @refl]),
        proof(mixed, :bot, [{:derived, :unbox}, @great, @refl]),
        proof(@truth, single(x), [{:order, {:literal, nil}}]),
        proof(@truth, :bot, [{:derived, :external}, @refl]),
        proof(@truth, :bot, [{:order, {:empty, :bot}}, @one, @refl]),
        proof(@truth, :bot, [{:derived, {:contradiction, @truth}}, @refl, @refl]),
        proof(@truth, @truth, [{:order, {:replace, {:var, 1}, :bot, :bot}}, @refl, @refl]),
        proof({:all, @truth}, @truth, [{:bind, {:allL, @x}}, @refl]),
        proof(@truth, ex(@truth), [{:bind, {:exR, @x}}, @refl]),
        proof({:all, {:box, {:var, 1}}}, {:all, {:box, {:var, 1}}}, [@refl]),
        proof(@truth, @truth, [{:order, {:trans, @x}}, @refl, @refl]),
        proof(x, x, [{:order, {:hyp, 0}}]),
        fixed({:neg, @x}),
        fixed({:box, @x}),
        fixed({:arr, @x, :bot}),
        fixed({:all, {:box, {:var, 1}}}),
        fixed({:iUnion, @truth, {:neg, {:var, 1}}}),
        proof(@truth, eqv(x, x), [{:derived, {:fixed, x}}, {:derived, {:positive, x}}])
      ]
  end

  defp malformed do
    m = %{"lhs" => "bot", "rhs" => "bot", "proof" => []}

    args = [
      %{universe: %{index: -1, rule: "successor"}},
      %{map: %{index: "bot", rule: "beta"}},
      %{bridge: %{rule: %{direct: %{proof: %{}}}}},
      %{order: %{rule: "schema"}},
      %{bind: %{move: "allL"}},
      %{derived: %{rule: "trust"}},
      %{order: %{rule: %{hyp: %{index: -1}}}},
      "refl"
    ]

    [
      "{",
      "[]",
      "false",
      JSON.encode!(m),
      JSON.encode!(%{omega: m, extra: nil}),
      JSON.encode!(%{omega: Map.put(m, "extra", true)})
    ] ++
      Enum.map(args, &JSON.encode!(%{omega: %{m | "proof" => [&1]}})) ++
      Enum.map(
        [
          "top",
          "box",
          %{var: %{index: -1}},
          %{box: %{a: "bot", b: "bot"}},
          %{all: %{level: 0, body: "bot"}}
        ],
        &JSON.encode!(%{omega: %{m | "lhs" => &1}})
      )
  end

  def run(dir) do
    lean = examples()
    true = Enum.all?(laws(), &(&1 in lean))
    ex = laws() ++ small() ++ bridges() ++ presentations()
    positive = lean ++ ex

    rejected =
      negative() ++
        for {a, b, rs} <- positive, edit <- [Enum.drop(rs, -1), rs ++ [@refl]], do: {a, b, edit}

    variants =
      for {a, b, rs} <- lean,
          i <- Enum.uniq([0, div(length(rs), 2), length(rs) - 1]),
          op <- [@refl, {:derived, :box}, {:order, {:hyp, 0}}],
          Enum.at(rs, i) != op,
          do: {a, b, List.replace_at(rs, i, op)}

    malformed = malformed()

    File.open!(Path.join(dir, "requests"), [:write], fn dst ->
      File.open!(Path.join(dir, "expected"), [:write], fn ans ->
        for {status, cases} <- [
              accepted: positive,
              rejected: rejected,
              invalid: malformed,
              compare: variants
            ],
            {c, i} <- Enum.with_index(cases) do
          text = if is_binary(c), do: c, else: Wire.encode_omega(c)
          result = Omega.check(text)

          if status != :compare and result != status,
            do: raise("case #{status} #{i} gave #{result}")

          IO.binwrite(dst, [text, "\n"])
          IO.puts(ans, result)
        end
      end)
    end)

    IO.puts(
      "Limit: #{length(lean)} Lean and #{length(ex)} Elixir proofs, #{length(rejected)} rejected, #{length(malformed)} malformed, #{length(variants)} edits"
    )
  end
end

OmegaTest.run(hd(System.argv()))
