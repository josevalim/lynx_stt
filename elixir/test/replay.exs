for part <- ~w(wire machine algebra annotation symbolic dependent checker) do
  Code.require_file("../lib/proof_stt/#{part}.ex", __DIR__)
end

defmodule ProofSTT.ReplayTest do
  alias ProofSTT.{Checker, Dependent, Wire}
  import ProofSTT.Algebra

  defp examples do
    checker = Path.expand(".lake/build/bin/algebra")
    {names, 0} = System.cmd(checker, ["--list"])

    Enum.reduce(String.split(names), {[], []}, fn name, {ordinary, shared} ->
      {s, 0} = System.cmd(checker, ["--example", name])
      {:ok, c} = Wire.decode(s)
      :accepted = Checker.check(s)

      case JSON.decode!(s) do
        %{"nodes" => _} ->
          {ordinary, [String.trim(s) | shared]}

        _ ->
          {:ok, ^c} = Wire.decode(Wire.encode(c))
          {:ok, ^c} = Wire.decode(Wire.encode_shared(c))
          {compact, 0} = System.cmd(checker, ["--shared", name])
          {:ok, ^c} = Wire.decode(compact)
          :accepted = Checker.check(compact)
          {[c | ordinary], [String.trim(compact) | shared]}
      end
    end)
  end

  defp edit_bundle(s) do
    data = JSON.decode!(s)
    rs = data["root"]["proof"]
    # Every shortened prefix leaves outstanding goals.
    shorter = JSON.encode!(put_in(data, ["root", "proof"], Enum.drop(rs, -1)))
    :rejected = Checker.check(shorter)

    shifted =
      JSON.encode!(put_in(data, ["root", "proof"], List.delete_at(rs, div(length(rs), 2))))

    [shorter, shifted]
  end

  defp good do
    x = {:var, 0}
    p = {:atom, "P"}
    t = {:arr, nil, p}
    b = {:join, nil, {:prod, p, x}}
    m = mu(b)
    rec_copy = {:recList, nil, {:cons, {:var, 1}, {:var, 0}}}
    id_list = {:lam, {:app, rec_copy, x}}
    cp = {:prod, p, nil}

    [
      {top(), single({:lam, x}), [{:fact, {:capture, [], x}}, :refl]},
      {top(), inc({:lam, x}, {:arr, p, p}),
       [{:fact, {:evaluate, [], x, p}}, :both, :both, {:literal, p}, :refl, {:literal, p}]},
      {top(), Dependent.typed(Dependent.call({:lam, x}, p), p),
       [
         {:fact, {:invoke, {:lam, x}, p, p}},
         :both,
         {:literal, {:lam, x}},
         :both,
         {:literal, p},
         {:reflect, {:lam, x}, {:arr, p, p}},
         :identity,
         :refl
       ]},
      {{:lam, x}, {:arr, p, top()}, [{:program, p, {:cast, x, top()}}, :refl, {:bool, 8}]},
      {{:lam, {:ifNil, x, p, nil}}, {:arr, nil, p},
       [{:program, nil, {:select, x, true, p, nil}}, :refl, :refl]},
      {{:lam, {:ifNil, x, p, nil}}, {:arr, p, nil},
       [{:program, p, {:select, x, false, nil, p}}, :refl, :apart]},
      {{:prod, p, nil}, {:prod, p, nil}, [:bindFst, :prod, :read, {:bool, 32}, :refl]},
      {nil, nil, [:element, :read, {:bool, 32}]},
      {nil, nil,
       [
         {:component, p, true},
         {:trans, single(p)},
         {:literal, p},
         :left,
         :refl,
         :prod,
         :refl,
         {:bool, 8}
       ]},
      {p, {:neg, nil}, [:apart]},
      {{:prod, p, nil}, {:neg, {:prod, {:neg, p}, top()}}, [{:prodApart, true}, :conv]},
      {{:prod, p, nil}, {:neg, {:prod, top(), p}}, [{:prodApart, false}, :apart]},
      {cp, {:neg, {:prod, p, p}}, [:apart]},
      {{:lam, x}, {:neg, {:lam, nil}}, [:apart]},
      {{:meet, t, {:arr, p, nil}}, {:arr, {:meet, nil, p}, {:meet, p, nil}}, [:overlap, :refl]},
      {{:arr, top(), p}, {:arr, {:join, nil, p}, p},
       [:partition, :arr, {:bool, 8}, :refl, :arr, {:bool, 8}, :refl]},
      {{:all, {:neg, {:neg, p}}}, {:all, p},
       [{:schema, {:all, {:neg, {:neg, {:var, 1}}}}, {:all, {:var, 1}}, [p]}, :conv]},
      {top(), {:all, imp({:all, {:var, 1}}, {:all, {:var, 1}})},
       [:allR, :into, :right, {:schema, {:all, {:var, 1}}, {:all, {:var, 1}}, [x]}, :refl]},
      {t, t, [:arr, :refl, :refl]},
      {{:neg, p}, {:neg, p}, [:neg, :refl]},
      {{:meet, p, nil}, nil, [:right, :refl]},
      {nil, top(), [{:cut, nil, top()}, {:bool, 5}, {:hyp, 0}]},
      {ex(nil), nil, [:exL, :refl]},
      {m, inst(b, m), [{:unroll, b}, :refl]},
      {inst(b, p), inst(b, top()), [{:mono, b, p, top()}, {:bool, 5}]},
      {top(), single(cp), [{:paired, p, nil}, {:literal, p}, {:literal, nil}]},
      {id_list, {:arr, cp, cp}, [{:compute, 12}]},
      {{:lam, {:ifNil, x, {:atom, "P"}, nil}}, {:arr, nil, p}, [{:compute, 4}]},
      {{:all, {:all, {:prod, {:var, 1}, x}}}, {:all, {:prod, p, x}}, [{:allL, p}, :refl]},
      {top(), {:all, imp(inc(x, nil), {:all, inc({:var, 1}, nil)})},
       [:allR, :intro, :allR, {:hyp, 0}]}
    ]
  end

  defp bad do
    p = {:atom, "P"}
    x = {:var, 0}
    neg = {:neg, x}
    f = {:lam, x}
    omega = {:lam, {:app, x, x}}

    [
      {top(), single(Dependent.close([top()], x)),
       [{:fact, {:capture, [top()], x}}, :both, {:literal, top()}, :refl]},
      {top(), inc(f, {:arr, p, p}),
       [{:fact, {:evaluate, [], x, nil}}, :both, :both, {:literal, nil}, :refl, {:literal, nil}]},
      {top(), inc({:lam, {:var, 1}}, {:arr, p, :bot}),
       [
         {:fact, {:evaluate, [], {:var, 1}, p}},
         :both,
         :both,
         {:literal, p},
         :refl,
         {:literal, :bot}
       ]},
      {top(), Dependent.typed(Dependent.call(f, p), nil),
       [
         {:fact, {:invoke, f, p, p}},
         :both,
         {:literal, f},
         :both,
         {:literal, p},
         {:reflect, f, {:arr, p, p}},
         :identity,
         :refl
       ]},
      {top(), elem(Dependent.fact({:unpack, nil, p, x}), 0),
       [
         {:fact, {:unpack, nil, p, x}},
         :both,
         {:literal, nil},
         {:reflect, nil, Dependent.sum(p, x)},
         :refl
       ]},
      {f, {:arr, p, nil}, [{:program, p, nil}, :refl]},
      {{:lam, {:var, 1}}, {:arr, nil, nil}, [{:program, nil, {:var, 1}}, :refl]},
      {f, {:arr, p, nil}, [{:program, p, {:cast, x, nil}}, :refl, :refl]},
      {omega, {:arr, nil, nil}, [{:program, nil, {:app, x, x}}, :refl, :refl]},
      {{:lam, {:ifNil, x, p, nil}}, {:arr, nil, nil},
       [{:program, nil, {:select, x, false, nil, p}}, :refl, :refl]},
      {{:lam, {:ifNil, x, p, nil}}, {:arr, nil, p},
       [{:program, nil, {:select, x, true, p, x}}, :refl, :refl]},
      {{:lam, {:recList, nil, p}}, {:arr, nil, {:arr, list_of(nil), nil}},
       [{:program, nil, {:recList, nil, nil, nil, p}}, :refl, :refl, :refl]},
      {nil, p, [{:component, :bot, true}, {:bool, 24}, {:bool, 24}]},
      {nil, p, [{:component, nil, false}, {:bool, 24}, :refl]},
      {top(), {:all, eqv(x, x)}, [:allR, {:reduce, 1, x, x}, {:bool, 32}]},
      {top(), {:all, single(x)}, [:allR, {:singletonOf, x}, {:bool, 32}]},
      {top(), eqv(p, nil), [{:reduce, 1, nil, nil}]},
      {top(), eqv(p, nil), [{:reduce, 1, p, nil}]},
      {nil, {:neg, nil}, [:apart]},
      {{:prod, p, nil}, {:neg, {:prod, p, nil}}, [{:prodApart, true}, :apart]},
      {{:prod, p, nil}, {:neg, {:prod, p, nil}}, [{:prodApart, false}, :apart]},
      {{:prod, nil, nil}, {:neg, {:prod, nil, nil}}, [:apart]},
      {{:arr, nil, nil}, {:neg, {:arr, nil, p}}, [:apart]},
      {nil, p, [{:schema, x, x, [nil]}, :refl]},
      {top(), {:all, imp(inc(x, :bot), inc(nil, :bot))},
       [:allR, :intro, {:reflect, nil, :bot}, {:schema, x, :bot, [nil]}, :read, {:hyp, 0}]},
      {top(), {:all, imp({:all, x}, {:all, x})},
       [:allR, :into, :right, {:schema, {:all, {:var, 1}}, {:all, {:var, 1}}, [x]}, :refl]},
      {{:meet, {:arr, nil, nil}, {:arr, p, p}}, {:arr, {:join, nil, p}, nil}, [:overlap, :refl]},
      {{:arr, nil, p}, {:arr, {:join, nil, p}, p}, [:partition, :refl, :refl]},
      {top(), :bot, [:refl]},
      {top(), :bot, [{:bool, 50}]},
      {top(), :bot, [{:hyp, 0}]},
      {nil, nil, []},
      {nil, nil, [:refl, :refl]},
      {x, x, [:refl]},
      {top(), imp(nil, :bot), [:intro, {:bool, 20}]},
      {top(), {:all, imp(inc(x, nil), {:all, inc(x, nil)})}, [:allR, :intro, :allR, {:hyp, 0}]},
      {mu(neg), inst(neg, mu(neg)), [{:unroll, neg}, :refl]},
      {inst(neg, mu(neg)), mu(neg), [{:fold, neg}, :refl]},
      {{:neg, nil}, {:neg, top()}, [{:mono, neg, nil, top()}, {:bool, 6}]},
      {f, {:arr, nil, nil}, [{:compute, 1}]},
      {f, {:arr, nil, {:atom, "other"}}, [{:compute, 100}]},
      {omega, {:arr, omega, nil}, [{:compute, 20}]},
      {top(), single(top()), [{:literal, top()}]},
      {top(), {:all, inc(x, top())}, [:allR, {:reflect, top(), x}, {:bool, 5}]},
      {{:all, {:all, {:var, 1}}}, {:all, x}, [{:allL, nil}, :refl]}
    ]
  end

  defp malformed do
    [
      "{",
      "null",
      ~s({"lhs":"nil","rhs":"nil","proof":[{"fact":{"schema":{"capture":{"env":["nil"],"body":"bot"}}}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"fact":{"schema":{"evaluate":{"env":[],"arg":"nil","body":{"fst":{"p":"bot"}}}}}}]}),
      ~s({"nodes":["nil"],"root":{"lhs":{"var":{"index":0}},"rhs":{"var":{"index":0}},"proof":[{"fact":{"schema":{"capture":{"env":[{"var":{"index":1}}],"body":"nil"}}}}]}}),
      ~s({"nodes":["nil"],"root":{"lhs":"nil","rhs":"nil","proof":["refl"]}}),
      ~s({"nodes":[],"root":{"lhs":{"var":{"index":0}},"rhs":{"var":{"index":0}},"proof":["refl"]}}),
      ~s({"nodes":[{"neg":{"a":{"var":{"index":0}}}}],"root":{"lhs":{"var":{"index":0}},"rhs":{"var":{"index":0}},"proof":["refl"]}}),
      ~s({"nodes":["nil"],"root":{"lhs":{"var":{"index":0}},"rhs":{"var":{"index":0}},"proof":[{"trans":{"mid":{"var":{"index":1}}}}]}}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"program":{"domain":"nil","body":{"cast":{"term":"nil"}}}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"program":{"domain":"nil","body":{"select":{"test":"nil","onNil":0,"taken":"nil","skipped":"nil"}}}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"schema":{"lhs":"nil","rhs":"nil","args":[false]}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"schema":{"lhs":"nil","rhs":"nil","args":"nil"}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":["refl"],"extra":1}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"hyp":{"index":-1}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":[{"hyp":{"index":"0"}}]}),
      ~s({"lhs":"nil","rhs":"nil","proof":["axiom"]}),
      ~s({"lhs":{"lam":{"body":{"var":{"index":1,"extra":2}}}},"rhs":"nil","proof":[]}),
      ~s({"lhs":"nil","rhs":{"pred":{"name":"importLean"}},"proof":[]})
    ]
  end

  def run(dir) do
    {ordinary, shared} = examples()
    positives = ordinary ++ good()
    negatives = bad()

    for c <- positives do
      unless Checker.check(Wire.encode(c)) == :accepted,
        do: raise("unexpected rejection #{inspect(c)}")
    end

    for c <- negatives do
      :rejected = Checker.check(Wire.encode(c))
    end

    for s <- malformed() do
      :invalid = Checker.check(s)
    end

    # Differential checks include deletions and replacements. A changed
    # derivation may itself be valid, so only agreement is asserted here.
    edits =
      for {a, b, rs} <- positives,
          {_, i} <- Enum.with_index(rs),
          variant <- [
            List.delete_at(rs, i),
            List.replace_at(rs, i, :refl),
            List.replace_at(rs, i, {:hyp, 0})
          ] do
        {a, b, variant}
      end

    changes = Enum.flat_map(shared, &edit_bundle/1)

    data =
      Enum.map(positives ++ negatives ++ edits, &Wire.encode/1) ++
        shared ++ changes ++ malformed()

    File.write!(Path.join(dir, "requests"), Enum.map(data, &[&1, "\n"]))

    File.write!(
      Path.join(dir, "elixir"),
      Enum.map(data, &[Atom.to_string(Checker.check(&1)), "\n"])
    )

    IO.puts(
      "Tested #{length(positives)} valid, #{length(shared)} shared, #{length(negatives)} rejected, #{length(malformed())} malformed and #{length(edits) + length(changes)} edited certificates"
    )
  end
end

ProofSTT.ReplayTest.run(hd(System.argv()))
