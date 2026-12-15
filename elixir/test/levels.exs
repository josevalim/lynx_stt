Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

Code.require_file("tarski.exs", __DIR__)

defmodule LevelTest do
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Calculation, Levels, Higher, Pointwise, Recursor}
  import ProofSTT.Foundation.Ranked
  import ProofSTT.Foundation.LevelProof
  @x {:var, 0}
  @refl {:order, :refl}
  @top {:order, :top}
  @left {:order, :left}
  @right {:order, :right}
  @one {:bridge, {:literal, nil}}
  @b {:box, {:lit, nil}}
  @b_single {:bridge, {:boxed, 0, {:lit, nil}}}

  defp examples do
    checker = Path.expand(".lake/build/bin/foundation")
    {names, 0} = System.cmd(checker, ["--list", "--levels"])

    for name <- String.split(names) do
      {s, 0} = System.cmd(checker, ["--example", name, "--levels", "--shared"])
      {:ok, c} = Wire.decode_levels(s)
      true = JSON.decode!(s) == JSON.decode!(Wire.encode_levels_shared(c))
      c
    end
  end

  defp laws do
    p = Higher.predicate()
    q = Higher.arrow(p, :prop)

    [higher_induction(), leibniz(p), higher_beta(q), higher_eta(p, :prop), powersets(1)] ++
      for(op <- [:plus, :times], point <- [:zero, :succ], do: arithmetic(op, point))
  end

  defp generated do
    a = truth()
    b = box(a)
    c = box(b)
    e = {:meet, a, top()}
    q = {:join, b, {:neg, b}}
    v = {:box, {:prod, @x, @x}}

    simple = [
      proof(1, {:neg, top()}, {:neg, b}, [{:order, :neg}, @top]),
      proof(1, top(), q, [
        {:order, {:byCases, b}},
        {:order, :inl},
        @right,
        @refl,
        {:order, :inr},
        @right,
        @refl
      ]),
      proof(1, {:join, b, b}, b, [{:order, :casesOf}, @refl, @refl]),
      proof(2, {:prod, c, c}, {:prod, top(), c}, [{:order, :prod}, @top, @refl]),
      proof(1, diff(b, b), :bot, [{:order, :contra}, @refl]),
      proof(0, {:arr, top(), a}, {:arr, a, top()}, [{:order, :arr}, @top, @top]),
      proof(1, box(e), b, [
        {:order, {:replace, 0, box(@x), e, a}},
        @left,
        @refl,
        both(@refl, @top)
      ]),
      proof(1, inst(v, e), inst(v, a), [
        {:order, {:replace, 0, v, e, a}},
        @left,
        @refl,
        both(@refl, @top)
      ]),
      proof(1, b, b, [{:bind, :value}, hyp(1)]),
      proof(0, a, {:all, 3, a}, [{:bind, :allR}, @refl]),
      proof(0, {:all, 2, a}, a, [{:bind, {:allL, c}}, @refl]),
      proof(0, inter(1, top(), a), a, [{:bind, {:interL, b}}, @b_single, @top, @refl]),
      proof(0, a, inter(2, top(), a), [{:bind, :interR}, @refl]),
      proof(1, b, lift_set(0, a), witness(a, @one, @refl, @refl)),
      proof(2, c, lift_set(1, b), witness(b, @b_single, @refl, @refl)),
      proof(
        0,
        a,
        member(0, a, universe(0)),
        reflect(1, b, universe(0), [{:bind, {:exR, a}}, @refl])
      ),
      proof(1, b, power(0, top()), power_r(0, a, top(), @top)),
      proof(1, b, power(0, a), power_r(0, a, a, @refl)),
      proof(2, c, power(1, b), power_r(1, b, b, @refl)),
      proof(1, b, top(), read(1, b, top(), reflect(1, b, top(), @top))),
      proof(0, a, every(1, b, inc(1, @x, b)), universal(reflect(1, @x, b, hyp(1)))),
      proof(0, a, every_type(1, inc(1, @x, @x)), generalize(reflect(1, @x, @x, @refl)))
    ]

    imports =
      for name <- ~w(map identityIn mixed oldMap separation infinite) do
        {text, 0} = System.cmd(Path.expand(".lake/build/bin/foundation"), ["--example", name])
        {:ok, bundle} = Wire.decode_foundation(text)
        import_base(bundle)
      end

    boxed = select(member(0, :bot, box(@x)), top())
    true = ProofSTT.Foundation.Ranked.valid?(boxed, [0], 0)
    :error = recursive(0, boxed)
    :error = recursive(1, {:neg, @x})
    :error = recursive(0, {:arr, @x, truth()})
    false = positive?({:box, {:neg, @x}})
    true = positive?({:box, {:all, 1, @x}})

    higher =
      for i <- 0..3, reduce: [] do
        acc ->
          t = {:join, box(:bot), {:prod, universe(i), @x}}
          {:ok, m} = recursive(i + 1, t)
          next = inst(t, m)
          mixed = {:iUnion, i, top(), {:prod, box(@x), {:var, 1}}}
          {:ok, v} = recursive(i + 1, mixed)

          [
            cantor(i),
            lists(i),
            proof(i + 1, next, m, fold(i + 1, t)),
            proof(i + 1, m, next, unroll(i + 1, t)),
            proof(i + 1, inst(mixed, v), v, fold(i + 1, mixed))
            | acc
          ]
      end

    mixed = for i <- 0..3, j <- 0..3, c <- cross(i, j), do: c

    forms =
      for a <- [:num, :prop, Higher.predicate(), Higher.arrow(:prop, :num)],
          law <- [leibniz(a), higher_beta(a), higher_eta(a, :num), higher_eta(:prop, a)],
          do: law

    evaluations =
      for program <- [:input, nil, {:atom, "ok"}, {:ifNil, nil, :input}, :second] do
        target = single(0, Calculation.apply_program(program, a))
        proof(0, truth(), target, calculated_singleton(program, a, @one))
      end

    simple ++
      evaluations ++
      forms ++
      laws() ++
      imports ++
      higher ++
      Enum.map(0..6, &round_trip/1) ++
      Enum.map(0..3, &polymorphic/1) ++ Enum.map(0..3, &unpack/1) ++ mixed
  end

  defp point(0), do: {truth(), @one}
  defp point(i), do: {box(:bot), {:bridge, {:boxed, i - 1, :bot}}}

  defp cross(i, j) do
    {x, sx} = point(i)
    {t, st} = point(j)
    a = top()
    b = t
    f = lambda(i, j, a, t)
    out = app(i, j, f, x)
    hf = lambda_typed(i, j, a, b, t, st, @refl)
    hx = typed_proof(i, x, a, sx, @top)
    eta_f = lambda(i, j, a, app(i, j, up(f), @x))
    k = max(i, j)
    p = pack(i, j, x, t)
    l = first(i, j, p)
    r = second(i, j, p)
    h = pair_in(i, j, a, b, x, t, hx, typed_proof(j, t, b, st, @refl))
    sigma = mixed_sum(i, j, a, b)
    projections = {:meet, typed(i, l, a), typed(j, r, inst(b, l))}

    [
      proof(0, truth(), typed(k, p, sigma), h),
      proof(0, truth(), projections, pair_out(i, j, a, b, p, h)),
      proof(0, truth(), {:meet, eqv(i, l, x), eqv(j, r, t)}, pair_beta(i, j, x, t, sx, st)),
      proof(0, truth(), eqv(k, pack(i, j, l, r), p), pair_eta(i, j, a, b, p, h)),
      proof(0, truth(), typed(j, out, b), application(i, j, a, b, f, x, hf, hx)),
      proof(0, truth(), eqv(j, out, t), beta(i, j, a, t, x, hx)),
      proof(0, truth(), eqv(max(i, j) + 1, eta_f, f), eta(i, j, a, b, f, hf))
    ]
  end

  defp rejected do
    a = truth()
    b = @b
    wrong = {[], {a, :bot, [@refl]}}
    valid = {[], {a, a, [@refl]}}
    f = lambda(0, 1, top(), box(@x))
    hx = typed_proof(0, a, top(), @one, @top)
    p = pack(0, 1, a, b)
    sig = mixed_sum(0, 1, top(), box(@x))
    hp = pair_in(0, 1, top(), box(@x), a, b, hx, typed_proof(1, b, b, @b_single, @refl))
    wrong_fiber = {:meet, typed(0, first(0, 1, p), top()), typed(1, second(0, 1, p), box(:bot))}
    bad_body = lambda_in(0, 1, top(), :bot, box(@x), {:bridge, {:boxed, 0, @x}}, @refl)

    x = {:run, :first, {:pair, @x, nil}}
    t = eqv(0, Calculation.expand([a], x), a)

    [
      proof(0, a, t, [{:calculate, {:reduce, x, @x, [nil], [a]}}, @one]),
      proof(0, a, t, [{:calculate, {:reduce, x, @x, [], []}}]),
      proof(0, a, t, [{:calculate, {:reduce, x, nil, [], [a]}}, @one]),
      proof(0, a, t, calculate(x, @x, 1, [{a, @refl}])),
      proof(
        0,
        a,
        single(0, Calculation.apply_program(:input, top())),
        calculated_singleton(:input, top(), @one)
      ),
      proof(0, a, wrong_fiber, pair_out(0, 1, top(), box(@x), p, hp)),
      proof(0, a, typed(1, p, sig), pair_in(1, 0, top(), box(@x), a, b, hx, @refl)),
      proof(
        0,
        a,
        typed(1, p, sig),
        pair_in(0, 1, top(), box(@x), a, b, hx, reflect(1, b, b, @refl))
      ),
      proof(
        0,
        a,
        typed(1, p, sig),
        pair_in(0, 1, top(), box(:bot), a, b, hx, typed_proof(1, b, b, @b_single, @refl))
      ),
      proof(0, a, a, pair_eta(0, 1_000_000_000, top(), :bot, p, hp)),
      proof(0, a, a, pair_beta(1_000_000_000, 0, a, a, @one, @one)),
      proof(2, f, mixed_pi(0, 1, top(), :bot), bad_body),
      proof(0, a, eqv(1, app(0, 1, f, a), box(:bot)), beta(0, 1, top(), box(@x), a, hx)),
      proof(0, a, eqv(1, app(0, 1, f, a), b), beta(0, 1, top(), box(@x), a, @refl)),
      proof(0, a, eqv(1, app(0, 1, f, a), b), beta(1, 0, top(), box(@x), a, hx)),
      proof(0, a, a, beta(1_000_000_000, 0, top(), a, a, hx)),
      proof(0, a, a, eta(0, 1_000_000_000, top(), a, f, hx)),
      proof(0, b, b, [@refl]),
      proof(1, a, a, [@refl]),
      proof(1, @x, @x, [@refl]),
      proof(1, {:arr, :bot, :bot}, {:arr, :bot, :bot}, [@refl]),
      proof(0, {:all, 1, @x}, {:all, 1, @x}, [@refl]),
      proof(1, {:all, 1, box(@x)}, {:all, 1, box(@x)}, [@refl]),
      proof(1, {:all, 0, @x}, {:all, 0, @x}, [@refl]),
      proof(1, {:iUnion, 1, a, b}, {:iUnion, 1, a, b}, [@refl]),
      proof(1, {:iUnion, 1, b, a}, {:iUnion, 1, b, a}, [@refl]),
      proof(0, a, a, cut(1, a, a, @refl, @refl)),
      proof(1, b, b, cut(0, b, b, @refl, @refl)),
      proof(0, a, a, [{:order, {:split, 1, a, a}}, @refl, @refl]),
      proof(1, b, b, [{:order, {:replace, 1, box(@x), a, a}}, @refl, @refl]),
      proof(1, b, b, [{:order, {:replace, 0, b, b, b}}, @refl, @refl]),
      proof(1, b, b, [{:order, {:hyp, 0}}]),
      proof(1, b, box(top()), [{:bridge, :box}, @top, @refl]),
      proof(1, box(:bot), b, [{:bridge, :box}, {:order, :bot}]),
      proof(0, a, ex(1, a), [{:bind, {:exR, a}}, @refl]),
      proof(0, {:all, 1, a}, a, [{:bind, {:allL, a}}, @refl]),
      proof(0, a, ex(0, a), [{:bind, {:exR, @x}}, @refl]),
      proof(0, a, {:iUnion, 1, top(), a}, witness(a, @one, @top, @refl)),
      proof(0, a, single(1, b), [{:bridge, {:boxed, 1, a}}]),
      proof(0, a, inc(0, a, :bot), reflect(0, a, :bot, @refl)),
      proof(1, b, power(0, :bot), power_r(0, a, :bot, @refl)),
      proof(0, a, :bot, [{:bridge, {:base, wrong}}]),
      proof(0, a, :bot, [{:bridge, {:base, valid}}]),
      proof(1, b, b, [{:bridge, {:base, valid}}]),
      proof(1, as_map(a, top()), space(0, top(), top()), [
        {:bridge, {:graph, a, top(), top()}},
        @one,
        @refl
      ])
    ]
  end

  defp bad_tables do
    r = fn i -> %{var: %{index: i}} end
    c = %{level: 0, lhs: r.(0), rhs: r.(0), proof: [%{order: %{rule: "refl"}}]}
    ref = %{neg: %{a: r.(0)}}
    bad_rule = %{bind: %{move: %{unionR: %{witness: r.(1)}}}}

    Enum.map(
      [
        %{nodes: [], root: c},
        %{nodes: [ref], root: c},
        %{nodes: [ref, "bot"], root: c},
        %{nodes: [%{box: %{a: "bot"}}], root: c},
        %{nodes: ["bot"], root: %{c | lhs: "bot"}},
        %{nodes: ["bot"], root: %{c | rhs: r.(1)}},
        %{nodes: ["bot"], root: %{c | proof: [bad_rule]}},
        %{nodes: ["bot"], root: c, extra: 0},
        %{nodes: ["bot"], root: 1},
        %{nodes: 1, root: c}
      ],
      &JSON.encode!/1
    )
  end

  defp malformed do
    c = JSON.decode!(Wire.encode_levels(proof(1, @b, @b, [@refl])))

    bad = [
      0,
      "box",
      "all",
      %{lit: %{value: 42}},
      %{box: %{a: "bot", extra: true}},
      %{all: %{body: "bot"}},
      %{iUnion: %{level: -1, domain: "bot", body: "bot"}}
    ]

    rules = [
      %{calculate: %{rule: %{reduce: %{lhs: "nil", rhs: "nil", via: 1, args: []}}}},
      %{calculate: %{rule: %{singleton: %{program: "invent", arg: "bot"}}}},
      %{pair: %{input: 0, output: 1, rule: %{beta: %{x: "bot"}}}},
      %{pair: %{input: 0, output: 1, rule: %{eta: %{domain: "bot", family: "bot", f: "bot"}}}},
      %{map: %{input: 0, output: 1, rule: %{beta: %{body: "bot"}}}},
      %{map: %{input: 0, output: -1, rule: "refl"}},
      %{order: %{rule: "unbox"}},
      %{bridge: %{rule: %{base: %{bundle: %{}}}}},
      %{bridge: %{rule: "graph"}},
      %{bind: %{move: %{unionR: %{}}}},
      "refl"
    ]

    [
      "{",
      "[]",
      "false",
      JSON.encode!(Map.delete(c, "level")),
      JSON.encode!(Map.put(c, "extra", false))
    ] ++
      Enum.map([-1, true, "1", nil, 2.1], &JSON.encode!(Map.put(c, "level", &1))) ++
      Enum.map(bad, &JSON.encode!(Map.put(c, "lhs", &1))) ++
      Enum.map(rules, &JSON.encode!(Map.put(c, "proof", [&1])))
  end

  defp recursion(lean) do
    # Compare complete statements, including the nested scope of the step
    # under two arguments, a graph binder and the type/code quantifiers.
    statements = for {0, {:lit, nil}, b, _} <- lean, do: b
    true = Recursor.statement(0, @x, truth(), {:prod, truth(), @x}) in statements
    true = Recursor.formation(0) in statements
    true = Recursor.vector_successor(0) in statements

    for i <- 0..3 do
      true = valid?(Recursor.formation(i), [], 0)
      true = valid?(Recursor.vector_successor(i), [], 0)
      false = valid?(Recursor.vec(i, @x, truth()), [i + 1], i)
    end

    bad =
      try do
        Recursor.fixed(1, box(truth()), {:var, 1})
      rescue
        ArgumentError -> :ill_scoped
      end

    :ill_scoped = bad

    Recursor.fixed(0, truth(), {:prod, truth(), @x}) ++
      Enum.flat_map(0..2, fn i ->
        Recursor.fixed(i + 1, box(Recursor.nil_at(i)), Recursor.vector_step(i, top()))
      end)
  end

  defp altered_length(lean) do
    claim = Pointwise.lengths()
    {0, t, ^claim, steps} = Enum.find(lean, &(elem(&1, 2) == claim))
    a = Recursor.vec(0, {:var, 2}, @x)
    b = Recursor.vec(0, {:var, 1}, {:prod, truth(), @x})
    spec = total(total({:var, 2}, {:var, 1}), total(a, b))
    f = {:lit, {:closure, ProofSTT.Foundation.Plan.erase(Pointwise.plan()), []}}
    wrong = every_type(0, every_type(0, every(0, Higher.carrier(:num), inc(0, f, spec))))
    true = valid?(wrong, [], 0)
    false = wrong == claim
    proof(0, t, wrong, steps)
  end

  def run(dir) do
    lean = examples()
    ex = generated() ++ TarskiTest.generated(lean) ++ recursion(lean)
    true = cantor(1) in lean and lists(0) in lean and round_trip(3) in lean
    true = Enum.all?(laws(), &(&1 in lean))
    true = unpack(0) in lean
    true = polymorphic(0) in lean and polymorphic(2) in lean
    positive = lean ++ ex

    negative =
      [altered_length(lean) | rejected()] ++
        for {i, a, b, rs} <- positive,
            edit <- [Enum.drop(rs, -1), rs ++ [@refl]],
            do: proof(i, a, b, edit)

    variants =
      for {i, a, b, rs} <- lean,
          n <- Enum.uniq([0, 1, div(length(rs), 2), length(rs) - 1]),
          n < length(rs),
          edit <- [
            List.replace_at(rs, n, @refl),
            List.delete_at(rs, n),
            List.replace_at(rs, n, hyp(0)),
            List.replace_at(rs, n, {:bridge, :box})
          ],
          edit != rs,
          do: proof(i, a, b, edit)

    malformed = malformed() ++ bad_tables()

    # Small suites exercise both representations. Induction over the
    # addition graph alone expands to more than 50 MB of unshared JSON.
    shared = Enum.map(positive, &Wire.encode_levels_shared/1)

    File.open!(Path.join(dir, "requests"), [:write], fn dst ->
      File.open!(Path.join(dir, "expected"), [:write], fn ans ->
        for {status, cases} <- [
              accepted: positive ++ shared,
              rejected: negative,
              invalid: malformed,
              compare: variants
            ],
            {c, index} <- Enum.with_index(cases) do
          text =
            cond do
              is_binary(c) -> c
              length(elem(c, 3)) > 500 -> Wire.encode_levels_shared(c)
              true -> Wire.encode_levels(c)
            end

          result = Levels.check(text)

          if status != :compare and result != status,
            do: raise("case #{status} #{index} gave #{result}")

          IO.binwrite(dst, [text, "\n"])
          IO.puts(ans, result)
        end
      end)
    end)

    IO.puts(
      "Levels: #{length(lean)} Lean and #{length(ex)} Elixir proofs, #{length(shared)} packed, #{length(negative)} rejected, #{length(malformed)} malformed, #{length(variants)} edits"
    )
  end
end

LevelTest.run(hd(System.argv()))
