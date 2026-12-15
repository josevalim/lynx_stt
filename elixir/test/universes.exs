Code.require_file("../lib/proof_stt/foundation.exs", __DIR__)

defmodule UniverseTest do
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.Calculus, as: C
  alias ProofSTT.Foundation.{OmegaProof, UniverseBridge, Universes, Types, Vectors, Indexed}
  alias ProofSTT.Foundation.{OmegaReduction, UniverseReduction}
  import ProofSTT.Foundation.UniverseProgram
  alias ProofSTT.Foundation.UniverseProof, as: P
  import ProofSTT.Foundation.UniverseTypes
  import ProofSTT.Foundation.LevelProof, only: [hyp: 1]
  import ProofSTT.Foundation.Types, only: [typed: 2, eqv: 2, inc: 2, every: 2]
  import ProofSTT.Foundation.OmegaTypes, only: [increasing: 1]

  @x {:var, 0}
  @truth {:lit, nil}
  @top {:neg, :bot}
  @refl {:order, :refl}
  @last {:order, :top}
  @one {:order, {:literal, nil}}
  @outer {:naming, :outer}

  defp examples do
    f = Path.expand(".lake/build/bin/foundation")
    {names, 0} = System.cmd(f, ["--list", "--universes"])

    for name <- String.split(names), into: %{} do
      {s, 0} = System.cmd(f, ["--example", name, "--universes"])
      {:ok, c} = Wire.decode_universes(s)
      true = JSON.decode!(s) == JSON.decode!(Wire.encode_universes(c))
      {name, c}
    end
  end

  defp same(lean) do
    native = %{
      "polyId" => P.identity(),
      "polyFormation" => P.space(),
      "treeInduction" => P.tree_induction(),
      "treeFormation" => P.trees(),
      "rootFunction" => P.root_function(),
      "leafIntro" => P.leaf(),
      "treeCompute" => P.compute(),
      "treeBeta" => P.beta(),
      "noncomputable" => P.diagonal(),
      "allLayers" => P.all_layers(),
      "cutoff" => P.relative(:cut),
      "room" => P.relative(:room),
      "liftDomain" => P.lift_domain(),
      "reflectTest" => P.truth_test(@truth, @top),
      "readMixed" =>
        P.read_in({:all, {:iUnion, @x, {:box, {:prod, @x, {:arr, {:var, 1}, {:neg, @x}}}}}})
    }

    native = Map.merge(native, Vectors.examples())
    true = Map.take(lean, Map.keys(native)) == native
    Map.values(native)
  end

  defp empty_family do
    d = %{indices: numbers(), constructors: []}

    spec = [
      {:order, :both},
      @outer,
      {:order, :both},
      {:formation, names(), :naturals},
      @outer,
      @refl
    ]

    for r <- [:form, {:induct, :bot}, {:function, :bot, []}] do
      P.schema({:indexed, d, names(), r}, spec)
    end
  end

  defp invalid_declarations(lean) do
    d = Vectors.declaration()
    [z, c] = d.constructors
    [a, b] = Vectors.branches()
    {[], @truth, goal, [{:indexed, ^d, u, {:beta, p, _, ^c, x, f}} | tail]} = lean["vecBeta"]
    {[], @truth, form, [_ | sig]} = lean["vecForm"]
    {[], @truth, intro, [{:indexed, ^d, ^u, {:intro, ^c, ^x, ^f}} | ps]} = lean["vecCons"]
    {[], @truth, fn_goal, [{:indexed, empty, ^u, _} | steps]} = List.last(empty_family())
    wrong_index = Indexed.at_index(d, @truth)
    extra = %{tag: "other", rhs: @truth}

    # In some cases the conclusion and every surviving branch are unchanged.
    # Reject the extra or reordered input before using the branch equations.
    bad_branches =
      for bs <- [
            [a],
            [b, a],
            [a, b, b],
            [a, b, extra],
            [a, %{b | rhs: {:var, 3}}],
            [%{a | tag: "other"}, b],
            [%{a | rhs: :bot}, b]
          ] do
        {[], @truth, goal, [{:indexed, d, u, {:beta, p, bs, c, x, f}} | tail]}
      end

    bad_signatures =
      for ks <- [
            [z, z],
            [z, %{c | tag: z.tag}],
            [z, %{c | fields: @x}],
            [z, %{c | result: {:var, 1}}],
            [z, %{c | arity: {:neg, {:var, 1}}}],
            [z, %{c | request: {:var, 2}}]
          ] do
        bad = %{d | constructors: ks}
        false = Indexed.signature?(bad, 0)
        {[], @truth, form, [{:indexed, bad, u, :form} | sig]}
      end

    wrong_field = {:prod, {:lit, {:cons, nil, nil}}, @truth}
    # Keep the actual zero-length tail and request a tail of length one.
    wrong_intro = {:indexed, d, u, {:intro, c, wrong_field, f}}
    {target, _} = Universes.schema(wrong_intro, 0, [])

    {_, _, _, packet_proof} =
      P.schema({:data, {:pair, numbers(), numbers(), @truth, @truth}}, [P.zero(), P.zero()])

    v = {:cons, nil, nil}
    one = [{:order, :both}, {:order, {:literal, v}}, P.reflect({:lit, v}, numbers(), :numeral)]

    {_, _, _, replacement} =
      packet =
      P.schema({:data, {:pair, numbers(), numbers(), {:lit, v}, @truth}}, [one, P.zero()])

    true = Universes.valid?(packet)
    true = List.starts_with?(ps, sig ++ packet_proof)
    bad_tail = sig ++ replacement ++ Enum.drop(ps, length(sig ++ packet_proof))

    bad_signatures ++
      bad_branches ++
      [
        {[], @truth, fn_goal, [{:indexed, empty, u, {:function, :bot, [extra]}} | steps]},
        {[], @truth, goal, [{:indexed, d, u, {:beta, {:var, 1}, [a, b], c, x, f}} | tail]},
        {[], @truth, intro, [{:indexed, d, u, {:intro, %{c | request: :bot}, x, f}} | ps]},
        {[], @truth, typed(Indexed.node_at(c, x, f), wrong_index), elem(lean["vecCons"], 3)},
        {[], @truth, target, [wrong_intro | bad_tail]},
        {[], @truth, form, [{:indexed, d, u, :form}, @refl]},
        {[], @truth, fn_goal, [{:indexed, empty, u, {:function, :bot, []}}]}
      ]
  end

  defp calculus(lean) do
    {:typed, _, p} = prop = C.identity(0)
    {:typed, f, q} = data = C.identity(1)
    one = {:singleton, nil}
    x = {:point, nil}
    ok = {:point, {:atom, "ok"}}
    b = {:pair, one, x}
    k = {:collapse, one, ok}
    g = {:apply, 1, f, one}

    a = {:sort, 0}
    rel = {:sigma, a, a}
    rep = {:classOf, a, rel, {:equal, x, x}}
    cls = {:quot, a, rel}

    examples = [
      {"propSort", 0, {:form, {:sort, 0}, 1}},
      {"proofId", 0, prop},
      {"proofIdType", 0, {:form, p, C.imax(1, 0)}},
      {"dataId", 1, data},
      {"dataIdType", 1, {:form, q, C.imax(2, 1)}},
      {"specialize", 1, {:convert, g, {:lam, 1, one, @x}}},
      {"applyId", 1, {:typed, {:apply, 1, g, x}, one}},
      {"package", 1, {:typed, b, {:sigma, {:sort, 1}, @x}}},
      {"unpack", 1, {:typed, {:snd, b}, one}},
      {"motive", 0, {:typed, :trivial, {:equal, :trivial, :trivial}}},
      {"motiveType", 0, {:form, {:equal, :trivial, :trivial}, 0}},
      {"forget", 0, {:typed, k, {:singleton, {:atom, "ok"}}}},
      {"forgetType", 0, {:form, {:singleton, {:atom, "ok"}}, 1}},
      {"forgetBeta", 0, {:convert, k, ok}},
      {"quotient", 0, {:form, cls, 1}},
      {"classOf", 0, {:typed, rep, cls}},
      {"sameClass", 0, {:convert, rep, {:classOf, a, rel, :void}}},
      {"compatible", 0, {:respects, a, rel, ok}},
      {"liftClass", 0, {:typed, {:descend, rep, ok}, {:singleton, {:atom, "ok"}}}},
      {"classBeta", 0, {:convert, {:descend, rep, ok}, ok}}
    ]

    for {name, height, judgment} <- examples do
      {levels, @truth, goal, _} = Map.fetch!(lean, name)
      true = length(levels) == height and goal == C.claim(judgment)
    end

    true = C.term({:trunc, one}) == {:box, Types.squash(read_set({:box, @truth}))}
    true = C.term({:fst, b}) == left(C.term(b))
    true = C.term({:apply, 0, x, x}) == @truth

    true =
      C.claim({:constant, one, @x}) ==
        every(
          read_set({:box, @truth}),
          every(read_set({:box, @truth}), eqv({:var, 1}, @x))
        )

    {[], @truth, statement, _} = lean["vecLengthCorrect"]
    true = statement == Vectors.correct()

    for {name, judgment} <- Vectors.judgments() do
      c = Map.fetch!(lean, name)
      true = C.proves?(Wire.encode_universes(c), 0, judgment)
    end

    false = C.scoped?({:core, {:var, 0}})
    false = C.scoped?({:core, {:var, 1.0}}, 2)
    false = C.scoped?({:core, {:lit, {:closure, {:var, -1}, []}}})
    false = C.scoped?({:lam, 0, :void, {:core, {:var, 1}}})
    true = C.scoped?({:core, {:iUnion, :bot, {:box, @x}}})
    false = C.scoped?({:lam, 0, :void, {:var, 1}})
    false = C.scoped?({:apply, 0, @x, :trivial})
    false = C.scoped?({:lam, 0, :void, {:point, {:closure, {:var, -1}, []}}})
    false = C.scoped?({:var, 0.1}, 1)
    false = C.scoped?({:sort, -1})
    false = C.scoped?({:pi, -1, one, @x})
    false = C.scoped?({:unknown, :void})
    text = Wire.encode_universes(lean["proofId"])
    true = C.proves?(text, 0, prop)
    false = C.proves?(text, 1, prop)
    false = C.proves?(text, 0, data)
    false = C.proves?(text, 0, {:typed, {:lam, 0, one, {:var, 1}}, p})
    false = C.proves?(text, 0, {:typed, :trivial, :void})
    false = C.proves?("{}", 0, prop)

    for {name, {[], @truth, goal, _}} <- [{"propSort", C.prop_sort()}, {"allRefl", C.reflexive()}] do
      {[], @truth, ^goal, _} = Map.fetch!(lean, name)
    end

    bad = {:respects, a, rel, @x}
    false = C.proves?(Wire.encode_universes(lean["compatible"]), 0, bad)

    Enum.map([:form, :identify, :intro, :respect, :induct, :elim, :beta], &P.quotient/1) ++
      [
        C.prop_sort(),
        C.reflexive(),
        C.point(nil),
        C.point({:atom, "ok"}),
        C.point({:closure, {:var, 1}, [{:atom, "captured"}]})
      ]
  end

  defp programs(lean) do
    {[], @truth, statement, [{:program, {:specify, f, a, b, @x}}, _, {:lower, {:runtime, c}} | _]} =
      copy = P.copy()

    {[], @truth, ^statement, _} = lean["copySpec"]
    {[], @truth, goal, rs} = graph = P.graph(c, Types.list_of(@top), @x)
    {[], @truth, ^goal, _} = lean["copyGraph"]
    {[], @truth, _, s} = copy
    {[_], @truth, quoted, _} = reflection = P.reflect_copy()
    {[_], @truth, ^quoted, _} = lean["reflectCopy"]
    funs = Types.funs()
    app = {:program, {:compute, @x, @truth, @truth}}
    {conclusion, _} = Universes.schema(app, 1, Types.extend([], funs))

    [
      copy,
      graph,
      UniverseBridge.runtime(c),
      reflection,
      P.read_in({:all, {:box, @x}}, 1),
      P.reflect_program(c, 1),
      P.schema({:program, {:recover, f, a, b}}, [
        {:order, {:trans, statement}},
        s,
        {:order, :left},
        @refl,
        rs
      ]),
      P.proof(every(funs, conclusion), [
        {:order, :both},
        @refl,
        {:bind, :interR},
        app,
        OmegaProof.have_type(0, @x, funs),
        {:order, :both},
        @one,
        P.reflect(@truth, @truth, @refl)
      ]),
      P.schema({:program, {:restrict, Types.total(@top, @top)}}),
      P.schema({:program, {:smallBase, Types.list_of(@top)}})
    ]
  end

  defp presentations(lean) do
    for name <- ~w(outer small0 polyId copySpec noncomputable), reduce: [] do
      acc ->
        {us, a, b, _} = c = Map.fetch!(lean, name)
        {[], @truth, body, rs} = fresh = UniverseReduction.hide(c)
        true = OmegaReduction.plain?(body)
        [fresh, UniverseReduction.restore(us, a, b, rs) | acc]
    end
  end

  defp valid do
    n = numbers()
    k = {:formation, names(), :naturals}
    s = [{:naming, {:smallOf, names(), n}}, k, @outer]
    e = P.reflect(@truth, @truth, @refl)
    eq = [{:order, :both}, e, e]
    f = P.schema({:data, {:pair, n, n, @truth, @truth}}, [P.zero(), P.zero()])
    pair = {:prod, @truth, @truth}

    fm =
      for r <- [:empty, :runtime, :naturals, {:literal, {:atom, "ok"}}, {:arr, @top, :bot}] do
        P.schema({:formation, inner(0), r}, P.close(0))
      end

    maps = [P.lift_domain(1)] ++ for i <- 1..2, c <- [P.identity(i), P.space(i)], do: c

    deps =
      for op <- [:union, :sigma, :pi, :w] do
        # In the body the bound input occurs at depth zero.
        P.schema({:formation, names(), {op, n, @x}}, [
          @outer,
          k,
          @outer,
          {:formation, names(), {:sub, @x, n}},
          @outer,
          k,
          @outer,
          hyp(1)
        ])
      end

    pairs = for op <- [:left, :right, :eta], do: P.schema({:data, {op, n, n, pair}}, elem(f, 3))

    bridges =
      for p <- [
            OmegaProof.identity(),
            OmegaProof.fixed({:prod, @truth, @x}),
            {{:box, @truth}, {:box, @truth}, [@refl]}
          ],
          fun <- [&UniverseBridge.direct/1, &UniverseBridge.quote_proof/1],
          do: fun.(p)

    tower =
      for i <- 0..2,
          c <- [
            P.proof(closed(inner(i)), P.close(i)),
            P.schema({:naming, {:next, inner(i)}}, hyp(i), i + 1),
            P.schema({:naming, {:decode, inner(i)}}, hyp(i), i + 1),
            P.schema({:naming, {:classified, inner(i)}}, P.close(i))
          ],
          do: c

    fm ++
      maps ++
      deps ++
      pairs ++
      bridges ++
      tower ++
      [
        f,
        P.schema({:formation, names(), {:prod, n, n}}, [@outer, k, @outer, k, @outer]),
        P.schema({:formation, names(), {:box, n}}, [@outer, k, @outer]),
        P.schema({:formation, names(), {:power, n}}, [@outer, k, @outer]),
        P.schema({:naming, {:asCode, n}}, s),
        P.schema({:naming, {:intro, names(), n}}, [k, @outer]),
        P.schema({:data, {:congr, @x, @truth, @truth}}, eq),
        P.schema({:data, {:cast, n, @truth, @truth, @truth}}, [eq, P.zero()]),
        P.schema({:data, {:equal, @truth, @truth}}, [@one, eq]),
        P.schema({:data, {:betaL, @truth, @truth}}, [@one, @one]),
        P.schema({:data, {:betaR, @truth, @truth}}, [@one, @one]),
        P.schema({:tree, {:unfold, P.label(), P.slots()}}),
        P.schema({:tree, {:increasing, n, n}}),
        P.schema({:tree, {:recursive, P.label(), P.slots(), {:var, 2}}}),
        {[], n, n, [{:derived, :unbox}] ++ s ++ [@refl]},
        {[], {:box, n}, {:box, n}, [{:derived, :box}, @refl, @refl]},
        {[], {:box, n}, {:neg, n}, [{:derived, :external}, {:naming, {:outside, n}}]},
        P.proof(every(n, typed(@x, n)), [
          {:order, :both},
          @refl,
          {:bind, :interR},
          OmegaProof.have_type(0, @x, n)
        ]),
        P.proof(increasing({:iUnion, n, @x}), [{:derived, {:positive, {:iUnion, n, @x}}}])
      ]
  end

  defp rejects(lean) do
    {[d], a, b, rs} = P.identity()
    {[], p, q, [{:tree, {:beta, u, v, w, _, x, y}} | rest]} = P.beta()
    {[], _, _, [_, _, _, _ | _]} = P.compute()
    {[], left, right, [{:lower, {:quote, {l, r, _}}}]} = Map.fetch!(lean, "quote")
    old = {l, r, []}
    [small0, small1] = levels(2)
    {[], s, t, [{:lower, {:runtime, {cs, {fnc, contract, proof}}}}]} = lean["runtime"]
    changed = {:lit, {:closure, nil, []}}
    {[], _, revealed, [hide | raw]} = UniverseReduction.hide(P.identity())
    wrong = {cs, {changed, contract, proof}}
    missing = {cs, {fnc, contract, []}}
    {[], h, j, [spec, dep, _ | tail]} = lean["copySpec"]
    call = output(@x, @x)
    {[_], _, lifted, lift_proof} = P.lift_domain()
    {[], _, ordered, [forall, forall2, rule | _]} = lean["trichotomy"]
    {[], _, under, [intro, _, _, _, cut, _ | cut_tail]} = lean["cutoff"]
    {[^d], @truth, quoted, [ask, strict, size | ev]} = lean["reflectYes"]
    {[], @truth, _, [{:classes, {:respect, carrier, relation, _}} | const]} = lean["compatible"]
    {[^d], @truth, computed, [run, _, _, evidence, _]} = lean["reflectCopy"]
    huge = {:var, 1_000_000_000}
    # Each candidate could prove arbitrary facts if a checker ignored the
    # shape of a universe declaration, missing premises or the import.
    [
      P.schema({:classes, {:respect, carrier, relation, @x}}, const),
      P.schema({:classes, {:respect, numbers(), @top, @x}}, [{:order, :both}, @refl, @refl]),
      P.schema({:classes, {:beta, numbers(), @top, @x, @truth}}, [@last, @refl, @refl]),
      {[], @truth, quoted, [ask, strict, size | ev]},
      {[d], @truth, quoted, [ask, strict, size]},
      {[d], @truth, quoted, [ask, strict, strict | ev]},
      {[d], @truth, quoted, [{:reflect, {:quote, d, @truth, :bot}}, strict, size | ev]},
      {[d], @truth, computed, [run, strict, size, evidence, {:lower, {:runtime, missing}}]},
      {[d], @truth, computed, [run, strict, size, evidence, {:lower, {:runtime, wrong}}]},
      {[], @truth, @truth, [{:reflect, {:read, d, huge}}]},
      {[], @truth, @truth, [{:reflect, {:test, d, huge, :bot}}]},
      {[], @truth, @truth, [{:reflect, {:direct, d, :bot, huge}}]},
      P.schema({:reflect, {:test, names(), :bot, :bot}}, [{:layer, :outer}, @refl]),
      P.schema(
        {:reflect, {:quote, d, @truth, :bot}},
        [strict, size, P.reflect(@truth, :bot, @refl)],
        1
      ),
      {[], @truth, lifted, lift_proof},
      {[], @truth, ordered, [forall, forall2, rule, hyp(0), hyp(1)]},
      {[], @truth, under,
       [intro, {:order, :both}, @refl, {:bind, :interR}, cut, hyp(1) | cut_tail]},
      P.schema({:layer, {:index, numbers()}}, P.zero()),
      P.schema({:layer, {:induction, :bot}}, hyp(0)),
      P.schema({:layer, {:induction, :bot}}, hyp(1)),
      P.schema({:layer, {:grow, :bot}}, {:layer, :start}),
      P.schema({:layer, {:closed, names()}}, {:naming, :outer}),
      {[], @truth, revealed, [{:presentation, {:hide, [], a, b}} | raw]},
      {[], @truth, revealed, [{:presentation, {:hide, [names()], a, b}} | raw]},
      {[], @truth, revealed, [hide, @refl]},
      {[], a, b, [{:presentation, {:restore, [d]}}, hide | raw]},
      {[d], a, b, [{:presentation, {:restore, []}}, hide | raw]},
      {[], s, t, [{:lower, {:runtime, wrong}}]},
      {[], base(changed), t, [{:lower, {:runtime, wrong}}]},
      {[], s, t, [{:lower, {:runtime, missing}}]},
      {[], h, j, [spec, dep, {:lower, {:runtime, missing}} | tail]},
      {[], h, j, [spec, dep, {:lower, {:runtime, wrong}} | tail]},
      P.schema({:program, {:flip, @truth, nil, nil}}, {:order, :apart}),
      P.schema({:program, {:separate, :bot, flip(call, nil, {:atom, "ok"})}}, [
        @refl,
        {:program, {:flip, call, nil, {:atom, "ok"}}},
        {:order, :apart}
      ]),
      P.schema({:program, {:recover, @truth, :bot, :bot}}, [@refl, @refl]),
      P.schema({:program, {:smallBase, @x}}),
      {[], a, b, rs},
      {[names()], a, b, rs},
      {[d, d], a, b, rs},
      {[small1, small0], a, b, rs},
      {[d, @x], a, b, rs},
      {[d], a, b, [{:order, :refl}]},
      {[d], @truth, small(names()), [hyp(0)]},
      {[names()], @truth, small(names()), [hyp(0)]},
      {[d], @truth, small(inner(1)), [hyp(0)]},
      {[d], @truth, named(d, d), [{:naming, {:next, d}}, hyp(0)]},
      {[], p, q, [{:tree, {:beta, u, v, w, @x, x, y}} | rest]},
      {[], p, q, [{:tree, {:beta, u, v, w, {:var, 2}, @truth, @truth}} | rest]},
      {[], p, q, [{:tree, {:beta, u, v, w, {:var, 2}, x, y}}, @refl]},
      {[], left, right, [{:lower, {:quote, old}}]},
      {[], left, right, [{:lower, {:quote, {huge, huge, [@refl]}}}]},
      {[], left, right, [{:lower, {:direct, {l, r, [@refl]}}}]},
      {[], @truth, :bot, []},
      {[], @truth, :bot, [{:naming, :outer}]},
      {[], @top, names(), [{:derived, :unbox}, @last, @refl]},
      {[], @truth, eqv(read_set({:box, @top}), @top), [{:naming, {:decode, @top}}, @last]},
      {[], @x, @x, [@refl]},
      {[], {:all, {:box, {:var, 1}}}, {:all, {:box, {:var, 1}}}, [@refl]},
      {[], @truth, increasing({:box, @x}), [{:derived, {:positive, {:box, @x}}}]},
      {[], @truth, inc(@truth, :bot), [{:derived, {:internal, @truth, :bot}}, @refl]},
      P.schema({:tree, {:induct, numbers(), :bot, {:var, 2}}}, @last),
      P.schema({:formation, names(), {:pi, @truth, {:var, 1}}}, [@outer, @last, @last]),
      P.schema({:map, {:beta, @top, @x, @truth}}, [@last, @one])
    ]
  end

  defp malformed do
    m = %{levels: [], lhs: "bot", rhs: "bot", proof: [%{order: %{rule: "refl"}}]}

    bad = [
      %{naming: %{rule: "trust"}},
      %{
        indexed: %{
          decl: %{indices: "bot", constructors: [], extra: true},
          domain: "bot",
          rule: "form"
        }
      },
      %{
        indexed: %{
          decl: %{indices: "bot", constructors: [%{tag: "nil", fields: "bot"}]},
          domain: "bot",
          rule: "form"
        }
      },
      %{
        indexed: %{
          decl: %{indices: "bot", constructors: []},
          domain: "bot",
          rule: %{function: %{p: "bot", bs: [%{tag: 1, rhs: "bot"}]}}
        }
      },
      %{
        indexed: %{
          decl: %{indices: "bot", constructors: []},
          domain: "bot",
          rule: %{compute: %{p: "bot", bs: [%{tag: "c", rhs: "bot", skip: true}], t: "bot"}}
        }
      },
      %{calculus: %{rule: "erase"}},
      %{classes: %{rule: %{respect: %{a: "bot", r: "bot", t: "bot", assume: true}}}},
      %{sort: %{rule: "prop"}},
      %{presentation: %{rule: %{hide: %{x: "bot", y: "bot"}}}},
      %{presentation: %{rule: %{restore: %{levels: false}}}},
      %{program: %{rule: %{smallBase: %{a: %{box: %{a: "bot"}}}}}},
      %{program: %{rule: %{total: %{fn: "nil", a: "bot", b: "bot", proof: true}}}},
      %{lower: %{rule: %{runtime: %{bundle: m}}}},
      %{formation: %{domain: "bot", rule: "pi"}},
      %{map: %{index: "bot", rule: "intro"}},
      %{layer: %{rule: %{stepAt: %{j: 997}}}},
      %{layer: %{rule: %{cut: %{d: "bot"}}}},
      %{reflect: %{rule: %{quote: %{d: "bot", a: "bot", b: "bot", true: true}}}},
      %{reflect: %{rule: %{read: %{t: "bot"}}}},
      %{reflect: %{rule: %{direct: %{d: "bot", a: %{box: %{a: "bot"}}, b: "bot"}}}},
      %{layer: %{rule: %{lift: %{d: "bot", e: "bot", a: "bot", proof: true}}}},
      %{tree: %{rule: "induct"}},
      %{data: %{rule: %{cast: %{family: "bot", x: "bot", y: "bot", t: -1}}}},
      %{lower: %{rule: %{direct: %{proof: m}}}},
      %{lower: %{rule: %{quote: %{proof: %{}}}}},
      %{order: %{rule: %{hyp: %{index: -1}}}},
      "refl"
    ]

    [
      "{",
      "false",
      "[]",
      JSON.encode!(m),
      JSON.encode!(%{omega: m}),
      JSON.encode!(%{universes: m, extra: nil}),
      JSON.encode!(%{universes: Map.delete(m, :levels)}),
      JSON.encode!(%{universes: %{m | levels: ["top"]}}),
      JSON.encode!(%{universes: %{m | levels: 2}}),
      JSON.encode!(%{universes: %{m | rhs: %{box: %{a: "bot", rank: 1}}}})
    ] ++
      Enum.map(bad, &JSON.encode!(%{universes: %{m | proof: [&1]}}))
  end

  def run(dir) do
    lean = examples()

    ex =
      same(lean) ++
        empty_family() ++ calculus(lean) ++ programs(lean) ++ presentations(lean) ++ valid()

    positive = Map.values(lean) ++ ex

    negative =
      rejects(lean) ++
        invalid_declarations(lean) ++
        for {us, x, y, rs} <- positive, r <- [Enum.drop(rs, -1), rs ++ [@refl]], do: {us, x, y, r}

    edits =
      for {_, {us, x, y, rs}} <- lean,
          i <- Enum.uniq([0, div(length(rs), 2), length(rs) - 1]),
          op <- [@refl, {:derived, :box}, hyp(0)],
          Enum.at(rs, i) != op,
          do: {us, x, y, List.replace_at(rs, i, op)}

    malformed = malformed()

    File.open!(Path.join(dir, "requests"), [:write], fn dst ->
      File.open!(Path.join(dir, "expected"), [:write], fn ans ->
        for {kind, cases} <- [
              accepted: positive,
              rejected: negative,
              invalid: malformed,
              compare: edits
            ],
            {c, i} <- Enum.with_index(cases) do
          text = if is_binary(c), do: c, else: Wire.encode_universes(c)
          result = Universes.check(text)
          if kind != :compare and result != kind, do: raise("case #{kind} #{i} gave #{result}")
          IO.binwrite(dst, [text, "\n"])
          IO.puts(ans, result)
        end
      end)
    end)

    IO.puts(
      "Universes: #{map_size(lean)} Lean and #{length(ex)} Elixir proofs, #{length(negative)} rejected, #{length(malformed)} malformed, #{length(edits)} edits"
    )
  end
end

UniverseTest.run(hd(System.argv()))
