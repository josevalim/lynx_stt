defmodule ProofSTT.Wire do
  @moduledoc """
  Strict JSON codec for the finite type, program and proof languages.
  Only tags from this closed schema can become atoms.
  """

  @data [
    {nil, []},
    {:atom, [name: :string]},
    {:var, [index: :nat]},
    {:lam, [body: :expr]}
  ]
  @types @data ++
           [
             {:bot, []},
             {:all, [body: :type]},
             {:neg, [a: :type]}
           ] ++ for(tag <- [:join, :meet, :prod, :arr], do: {tag, [a: :type, b: :type]})

  @exprs @data ++
           [
             {:cons, [head: :expr, tail: :expr]},
             {:app, [fn: :expr, arg: :expr]},
             {:ifNil, [test: :expr, yes: :expr, no: :expr]},
             {:recList, [base: :expr, step: :expr]}
           ]

  @annotations [
    {nil, []},
    {:atom, [name: :string]},
    {:var, [index: :nat]},
    {:lam, [domain: :type, body: :ann]},
    {:cons, [head: :ann, tail: :ann]},
    {:app, [fn: :ann, arg: :ann]},
    {:ifNil, [test: :ann, yes: :ann, no: :ann]},
    {:select, [test: :ann, onNil: :bool, taken: :ann, skipped: :expr]},
    {:recList, [elem: :type, result: :type, base: :ann, step: :ann]},
    {:cast, [term: :ann, target: :type]}
  ]

  @terms [
    {nil, []},
    {:atom, [name: :string]},
    {:var, [index: :nat]},
    {:pair, [left: :term, right: :term]},
    {:fst, [p: :term]},
    {:snd, [p: :term]},
    {:app, [fn: :term, arg: :term]},
    {:lam, [body: :term]}
  ]
  @facts [
    {:capture, [env: :types, body: :expr]},
    {:evaluate, [env: :types, body: :term, arg: :type]},
    {:invoke, [fn: :type, arg: :type, result: :type]},
    {:unpack, [p: :type, domain: :type, family: :type]}
  ]

  @programs [
    {:input, []},
    {nil, []},
    {:atom, [a: :string]},
    {:first, []},
    {:second, []},
    {:pair, [a: :prog, b: :prog]},
    {:thenDo, [a: :prog, b: :prog]},
    {:ifNil, [yes: :prog, no: :prog]},
    {:fold, [base: :prog, step: :prog]}
  ]
  @patterns [
    {nil, []},
    {:var, [index: :nat]},
    {:atom, [name: :string]},
    {:pair, [head: :pattern, tail: :pattern]},
    {:run, [program: :prog, arg: :pattern]}
  ]

  @rules Enum.map(
           ~w(refl conv left right both inl inr casesOf neg prod arr
    apart overlap partition exclude distribute element bindFst bindSnd allR exL into intro read identity)a,
           &{&1, []}
         ) ++
           [
             {:hyp, [index: :nat]},
             {:schema, [lhs: :type, rhs: :type, args: :types]},
             {:bool, [fuel: :nat]},
             {:cut, [a: :type, b: :type]},
             {:trans, [mid: :type]},
             {:allL, [arg: :type]},
             {:exR, [arg: :type]},
             {:reflect, [a: :type, b: :type]},
             {:fold, [body: :type]},
             {:unroll, [body: :type]},
             {:fact, [schema: :fact]},
             {:program, [domain: :type, body: :ann]},
             {:reduce, [fuel: :nat, lhs: :pattern, rhs: :pattern]},
             {:singletonOf, [value: :pattern]},
             {:prodApart, [first: :bool]},
             {:component, [other: :type, first: :bool]},
             {:compute, [fuel: :nat]},
             {:literal, [term: :type]},
             {:paired, [a: :type, b: :type]},
             {:mono, [template: :type, x: :type, y: :type]},
             {:replace, [template: :type, x: :type, y: :type]}
           ]

  # The revised grammar has a distinct wire schema. Runtime variables
  # inside quoted closures never participate in a type substitution.
  @values [
    {nil, []},
    {:atom, [name: :string]},
    {:cons, [head: :val, tail: :val]},
    {:closure, [body: :expr, env: :values]},
    {:recList, [base: :val, step: :expr, env: :values]}
  ]
  @ftypes [
            {:bot, []},
            {:lit, [value: :val]},
            {:var, [index: :nat]},
            {:neg, [a: :ftype]},
            {:all, [body: :ftype]},
            {:iUnion, [domain: :ftype, body: :ftype]}
          ] ++ for(tag <- [:join, :meet, :prod, :arr], do: {tag, [a: :ftype, b: :ftype]})

  @plans [
    {nil, []},
    {:atom, [name: :string]},
    {:var, [index: :nat]},
    {:cons, [head: :plan, tail: :plan]},
    {:lam, [domain: :ftype, body: :plan]},
    {:app, [fn: :plan, arg: :plan, result: :ftype]},
    {:applyDep, [fn: :plan, arg: :plan, family: :ftype]},
    {:ifNil, [test: :plan, yes: :plan, no: :plan]},
    {:recList, [element: :ftype, motive: :ftype, base: :plan, step: :plan]},
    {:ascribe, [body: :plan, target: :ftype]}
  ]

  @safety [
    {:proven, [body: :plan]},
    {:cons, [head: :safety, tail: :safety]},
    {:app, [fn: :safety, arg: :safety, result: :ftype]},
    {:again, [fn: :safety, arg: :safety]},
    {:ifNil, [test: :safety, yes: :safety, no: :safety]},
    {:ascribe, [body: :safety, target: :ftype]}
  ]
  @orders Enum.map(
            ~w(refl top bot left right both inl inr casesOf neg exclude disjoint prod pairL pairR apart unique)a,
            &{&1, []}
          ) ++
            [
              {:hyp, [index: :nat]},
              {:trans, [mid: :ftype]},
              {:cut, [x: :ftype, y: :ftype]},
              {:split, [x: :ftype, y: :ftype]},
              {:bool, [fuel: :nat]},
              {:schema, [lhs: :ftype, rhs: :ftype, args: :ftypes]},
              {:prodApart, [first: :bool]},
              {:literal, [v: :val]},
              {:paired, [x: :ftype, y: :ftype]},
              {:empty, [x: :ftype]},
              {:replace, [body: :ftype, x: :ftype, y: :ftype]}
            ]
  @binders Enum.map(~w(value unpack unionL unionMono interR allR exL)a, &{&1, []}) ++
             [
               {:unionR, [witness: :ftype]},
               {:interL, [witness: :ftype]},
               {:exR, [arg: :ftype]},
               {:allL, [arg: :ftype]}
             ]
  @calls Enum.map(
           ~w(arr kind partition overlap each distribute identity context expose restore)a,
           &{&1, []}
         ) ++
           [
             {:result, [fn: :ftype, arg: :ftype, output: :ftype]},
             {:observe, [fuel: :nat, fn: :val, arg: :val, outcome: :result]},
             {:cycle, [fuel: :nat, start: :nat, period: :nat, fn: :val, arg: :val]},
             {:safety, [body: :safety]},
             {:program, [input: :ftype, body: :plan]}
           ]

  @htypes [
            {:bot, []},
            {:lit, [value: :val]},
            {:var, [index: :nat]},
            {:neg, [a: :htype]},
            {:box, [a: :htype]},
            {:iUnion, [level: :nat, domain: :htype, body: :htype]},
            {:all, [level: :nat, body: :htype]}
          ] ++ for(tag <- [:join, :meet, :prod, :arr], do: {tag, [a: :htype, b: :htype]})
  @horders Enum.map(
             ~w(refl top bot left right both inl inr casesOf neg contra disjoint prod arr unique)a,
             &{&1, []}
           ) ++
             [
               {:hyp, [index: :nat]},
               {:trans, [mid: :htype]},
               {:cut, [level: :nat, x: :htype, y: :htype]},
               {:split, [level: :nat, x: :htype, y: :htype]},
               {:byCases, [x: :htype]},
               {:empty, [level: :nat, x: :htype]},
               {:replace, [level: :nat, body: :htype, x: :htype, y: :htype]}
             ]
  @hbinders Enum.map(~w(value unionL unionMono interR allR exL)a, &{&1, []}) ++
              [
                {:unionR, [witness: :htype]},
                {:interL, [witness: :htype]},
                {:allL, [arg: :htype]},
                {:exR, [arg: :htype]}
              ]
  @bridges [
    {:literal, [v: :val]},
    {:boxed, [level: :nat, a: :htype]},
    {:paired, [level: :nat, x: :htype, y: :htype]},
    {:box, []},
    {:unbox, []},
    {:graph, [fn: :htype, a: :htype, b: :htype]},
    {:base, [bundle: :foundation]}
  ]
  @pairs [
    {:intro, [domain: :htype, family: :htype, x: :htype, y: :htype]},
    {:elim, [domain: :htype, family: :htype, p: :htype]},
    {:beta, [x: :htype, y: :htype]},
    {:eta, [domain: :htype, family: :htype, p: :htype]}
  ]
  @maps [
    {:intro, [domain: :htype, family: :htype, body: :htype]},
    {:apply, [domain: :htype, family: :htype, f: :htype, x: :htype]},
    {:beta, [domain: :htype, body: :htype, x: :htype]},
    {:eta, [domain: :htype, family: :htype, f: :htype]}
  ]

  # The limit uses an unranked grammar with a componentwise box.
  # Lower-rank certificates retain the original table format.
  limit_schema = fn schema ->
    for {op, fields} <- schema do
      args =
        for {k, type} <- fields, do: {k, if(type in [:ftype, :htype], do: :otype, else: type)}

      {op, args}
    end
  end

  @otypes limit_schema.(@ftypes) ++ [{:box, [a: :otype]}]
  @oorders limit_schema.(Keyword.drop(@orders, [:schema, :bool])) ++ [{:arr, []}]
  @obinders limit_schema.(@binders)
  @omaps limit_schema.(@maps) ++ [{:ext, [domain: :otype, family: :otype, f: :otype, g: :otype]}]
  @ouniverses Enum.map(~w(successor stepUp region codes distinct)a, &{&1, []}) ++
                Enum.map(~w(boxed openBox closeBox lower)a, &{&1, [x: :otype]}) ++
                Enum.map(~w(boundedSigma boundedPi)a, &{&1, [domain: :otype, family: :otype]})

  # The larger universe model reuses the limit grammar and structural
  # rules. Its interpretations of boxes and proof declarations differ.
  terms = fn groups ->
    for {ops, keys} <- groups, op <- ops, do: {op, Enum.map(keys, &{&1, :otype})}
  end

  @records %{
    vdecl: [indices: :otype, constructors: :vctors],
    vctor: [tag: :string, fields: :otype, result: :otype, arity: :otype, request: :otype],
    vbranch: [tag: :string, rhs: :otype]
  }

  @schema [
    vnaming:
      terms.([
        {~w(outer large noAll)a, []},
        {~w(least contains)a, [:seed]},
        {[:bound], [:seed, :domain]},
        {~w(outside asCode decode)a, [:a]},
        {~w(intro smallOf)a, [:domain, :a]},
        {[:read], [:domain, :x]},
        {[:encode], [:x]},
        {[:move], [:domain, :target, :a]},
        {~w(classified grow next)a, [:domain]}
      ]),
    vformation: [
      {:literal, [v: :val]}
      | terms.([
          {~w(runtime naturals empty)a, []},
          {~w(arr join prod union sigma pi w)a, [:a, :b]},
          {[:sub], [:a, :bound]},
          {~w(box power)a, [:a]}
        ])
    ],
    vdata:
      terms.([
        {[:pair], [:a, :b, :x, :y]},
        {~w(left right eta)a, [:a, :b, :p]},
        {~w(betaL betaR equal irrel)a, [:x, :y]},
        {[:cast], [:family, :x, :y, :t]},
        {[:congr], [:family, :x, :y]}
      ]),
    vtree:
      terms.([
        {[:intro], [:a, :b, :x, :f]},
        {~w(unfold increasing)a, [:a, :b]},
        {[:induct], [:a, :b, :p]},
        {[:compute], [:a, :b, :p, :s, :t]},
        {[:function], [:a, :b, :p, :s]},
        {[:beta], [:a, :b, :p, :s, :x, :f]},
        {[:recursive], [:a, :b, :s]}
      ]),
    vreflect:
      [
        {:runtime, [d: :otype, a: :ftype]},
        {:direct, [d: :otype, a: :ftype, b: :ftype]}
      ] ++ terms.([{[:read], [:d, :t]}, {~w(test quote unquote)a, [:d, :a, :b]}]),
    vlayer:
      terms.([
        {~w(outer start limit zero)a, []},
        {~w(grow closed self outside size least ceiling)a, [:d]},
        {~w(index stepAt upper)a, [:j]},
        {~w(smaller compare gap embed)a, [:d, :e]},
        {[:lift], [:d, :e, :a]},
        {[:bound], [:d, :a]},
        {~w(cut room)a, [:d, :j]},
        {[:full], [:a]},
        {~w(forallIntro induction)a, [:p]},
        {[:specialize], [:d, :p]}
      ]),
    cexpr: [
      core: [expression: :otype],
      var: [index: :nat],
      sort: [level: :nat],
      void: [],
      singleton: [value: :val],
      point: [value: :val],
      pi: [level: :nat, domain: :cexpr, body: :cexpr],
      lam: [level: :nat, domain: :cexpr, body: :cexpr],
      apply: [level: :nat, fn: :cexpr, arg: :cexpr],
      sigma: [domain: :cexpr, body: :cexpr],
      pair: [first: :cexpr, second: :cexpr],
      fst: [pair: :cexpr],
      snd: [pair: :cexpr],
      equal: [lhs: :cexpr, rhs: :cexpr],
      trivial: [],
      trunc: [domain: :cexpr],
      collapse: [domain: :cexpr, body: :cexpr],
      quot: [carrier: :cexpr, relation: :cexpr],
      classOf: [carrier: :cexpr, relation: :cexpr, point: :cexpr],
      descend: [code: :cexpr, body: :cexpr]
    ],
    cgoal: [
      form: [a: :cexpr, i: :nat],
      typed: [t: :cexpr, a: :cexpr],
      convert: [t: :cexpr, s: :cexpr],
      constant: [a: :cexpr, t: :cexpr],
      respects: [a: :cexpr, r: :cexpr, t: :cexpr]
    ],
    vfamily: [
      form: [],
      fiber: [i: :otype],
      intro: [k: :vctor, x: :otype, f: :otype],
      forget: [t: :otype, i: :otype],
      index: [t: :otype],
      indexEq: [t: :otype, i: :otype],
      unfold: [],
      increasing: [],
      induct: [p: :otype],
      compute: [p: :otype, bs: :vbranches, t: :otype],
      function: [p: :otype, bs: :vbranches],
      beta: [p: :otype, bs: :vbranches, k: :vctor, x: :otype, f: :otype]
    ],
    vclasses:
      terms.([
        {[:form], [:d, :a, :r]},
        {[:intro], [:a, :r, :x]},
        {[:identify], [:a, :r, :x, :y]},
        {[:induct], [:a, :r, :p]},
        {[:respect], [:a, :r, :t]},
        {[:elim], [:a, :r, :b, :t, :q]},
        {[:beta], [:a, :r, :t, :x]}
      ]),
    vpresentation: [hide: [levels: :otypes, x: :otype, y: :otype], restore: [levels: :otypes]],
    vexec:
      [
        {:restrict, [a: :ftype]},
        {:smallBase, [a: :ftype]},
        {:dependent, [fn: :val, a: :ftype, b: :ftype]},
        {:total, [fn: :val, a: :ftype, b: :ftype]},
        {:branch, [x: :otype, p: :val, q: :val]},
        {:flip, [x: :otype, p: :val, q: :val]}
      ] ++
        terms.([
          {~w(table recover)a, [:f, :a, :b]},
          {[:compute], [:f, :a, :x]},
          {[:specify], [:f, :a, :b, :t]},
          {[:verify], [:f, :a, :b, :m]},
          {[:witness], [:f, :a, :m]},
          {[:separate], [:a, :t]}
        ]),
    vimport: [
      {:runtime, [bundle: :foundation]},
      {:direct, [proof: :ocert]},
      {:quote, [proof: :ocert]}
    ],
    vrule: [
      {:order, [rule: :oorder]},
      {:bind, [move: :obinder]},
      {:derived, [rule: :oderived]},
      {:naming, [rule: :vnaming]},
      {:formation, [domain: :otype, rule: :vformation]},
      {:map, [rule: :omap]},
      {:data, [rule: :vdata]},
      {:tree, [rule: :vtree]},
      {:classes, [rule: :vclasses]},
      {:indexed, [decl: :vdecl, domain: :otype, rule: :vfamily]},
      {:program, [rule: :vexec]},
      {:layer, [rule: :vlayer]},
      {:reflect, [rule: :vreflect]},
      {:presentation, [rule: :vpresentation]},
      {:numeral, []},
      {:lower, [rule: :vimport]}
    ],
    otype: @otypes,
    oorder: @oorders,
    obinder: @obinders,
    ouniverse: @ouniverses,
    omap: @omaps,
    obridge: [{:direct, [proof: :packed]}, {:quote, [proof: :packed]}],
    opresentation: [{:hide, [x: :otype, y: :otype]}, {:restore, []}],
    oderived: [
      {:internal, [x: :otype, y: :otype]},
      {:external, []},
      {:assume, [x: :otype, y: :otype, body: :otype]},
      {:contradiction, [x: :otype]},
      {:positive, [body: :otype]},
      {:fixed, [body: :otype]},
      {:induct, [body: :otype]},
      {:box, []},
      {:unbox, []}
    ],
    orule: [
      {:order, [rule: :oorder]},
      {:bind, [move: :obinder]},
      {:derived, [rule: :oderived]},
      {:universe, [index: :otype, rule: :ouniverse]},
      {:map, [index: :otype, rule: :omap]},
      {:numeral, []},
      {:presentation, [rule: :opresentation]},
      {:bridge, [rule: :obridge]}
    ],
    val: @values,
    htype: @htypes,
    horder: @horders,
    hbinder: @hbinders,
    bridge: @bridges,
    calculation: [
      {:singleton, [program: :prog, arg: :htype]},
      {:reduce, [lhs: :pattern, rhs: :pattern, via: :patterns, args: :htypes]}
    ],
    hmap: @maps,
    hpair: @pairs,
    hrule: [
      {:order, [rule: :horder]},
      {:bind, [move: :hbinder]},
      {:bridge, [rule: :bridge]},
      {:calculate, [rule: :calculation]},
      {:map, [input: :nat, output: :nat, rule: :hmap]},
      {:pair, [input: :nat, output: :nat, rule: :hpair]}
    ],
    ftype: @ftypes,
    plan: @plans,
    safety: @safety,
    order: @orders,
    binder: @binders,
    call: @calls,
    result: [{:ok, [value: :val]}, {:error, []}],
    frule: [{:order, [rule: :order]}, {:bind, [move: :binder]}, {:call, [rule: :call]}],
    type: @types,
    expr: @exprs,
    ann: @annotations,
    term: @terms,
    fact: @facts,
    prog: @programs,
    pattern: @patterns,
    rule: @rules
  ]
  @read (for {kind, tags} <- @schema, {tag, args} <- tags, into: %{} do
           {{kind, Atom.to_string(tag)},
            {tag, Enum.map(args, fn {k, v} -> {Atom.to_string(k), v} end)}}
         end)
  @write (for {kind, tags} <- @schema, {tag, args} <- tags, into: %{} do
            {{kind, tag}, args}
          end)

  def decode(text) do
    case JSON.decode(text) do
      {:ok, %{"nodes" => ns, "root" => c} = m} when map_size(m) == 2 and is_list(ns) ->
        # A child or a type field of the root is a reference. A variable
        # at a node's own root is an ordinary de Bruijn variable.
        table =
          Enum.reduce(ns, %{}, fn node, acc ->
            t = walk(:type, read(:type, node), acc)
            Map.put(acc, map_size(acc), t)
          end)

        {a, b, rs} = read_certificate(c)

        {:ok,
         {resolve(:type, a, table), resolve(:type, b, table),
          Enum.map(rs, &walk(:rule, &1, table))}}

      {:ok, m} ->
        {:ok, read_certificate(m)}

      _ ->
        :error
    end
  catch
    :invalid_certificate -> :error
  end

  @doc "Decode a closure calculus bundle, keeping all imports untrusted."
  def decode_foundation(text) do
    case JSON.decode(text) do
      {:ok, m} ->
        {:ok, read(:foundation, m)}

      _ ->
        :error
    end
  catch
    :invalid_certificate -> :error
  end

  defp read_main(%{"lhs" => a, "rhs" => b, "proof" => rs} = m)
       when map_size(m) == 3 and is_list(rs),
       do: {read(:ftype, a), read(:ftype, b), Enum.map(rs, &read(:frule, &1))}

  defp read_main(_), do: throw(:invalid_certificate)

  defp read_levels(%{"level" => i, "lhs" => a, "rhs" => b, "proof" => rs} = m)
       when map_size(m) == 4 and is_list(rs),
       do: {read(:nat, i), read(:htype, a), read(:htype, b), Enum.map(rs, &read(:hrule, &1))}

  defp read_levels(_), do: throw(:invalid_certificate)

  def decode_levels(text) do
    case JSON.decode(text) do
      {:ok, %{"nodes" => _} = m} -> expand_levels(read(:packed, m))
      {:ok, m} -> {:ok, read_levels(m)}
      _ -> :error
    end
  catch
    :invalid_certificate -> :error
  end

  def expand_levels({nodes, {i, a, b, rs}}) do
    table =
      Enum.reduce(nodes, %{}, fn node, acc ->
        Map.put(acc, map_size(acc), walk(:htype, node, acc))
      end)

    {:ok,
     {i, resolve(:htype, a, table), resolve(:htype, b, table),
      Enum.map(rs, &walk(:hrule, &1, table))}}
  catch
    :invalid_certificate -> :error
  end

  def encode_levels(c), do: JSON.encode!(levels_json(c))

  @doc "Store ranked term nodes once, including terms inside proof steps."
  def encode_levels_shared(c), do: JSON.encode!(write(:packed, pack_levels(c)))

  def pack_levels({i, a, b, rs}) do
    {x, table} = intern(:htype, a, {%{}, []})
    {y, table} = intern(:htype, b, table)
    {steps, {_, nodes}} = Enum.map_reduce(rs, table, &visit(:hrule, &1, &2))
    {Enum.reverse(nodes), {i, x, y, steps}}
  end

  @doc "Read explicit universe declarations and the unranked proof stream."
  def decode_universes(text) do
    case JSON.decode(text) do
      {:ok, %{"universes" => %{"levels" => us, "lhs" => a, "rhs" => b, "proof" => rs} = c} = m}
      when map_size(m) == 1 and map_size(c) == 4 and is_list(us) and is_list(rs) ->
        {:ok,
         {Enum.map(us, &read(:otype, &1)), read(:otype, a), read(:otype, b),
          Enum.map(rs, &read(:vrule, &1))}}

      _ ->
        :error
    end
  catch
    :invalid_certificate -> :error
  end

  def encode_universes({us, a, b, rs}) do
    JSON.encode!(%{
      universes: %{
        levels: Enum.map(us, &write(:otype, &1)),
        lhs: write(:otype, a),
        rhs: write(:otype, b),
        proof: Enum.map(rs, &write(:vrule, &1))
      }
    })
  end

  def decode_omega(text) do
    case JSON.decode(text) do
      {:ok, %{"omega" => %{"lhs" => a, "rhs" => b, "proof" => rs} = c} = m}
      when map_size(m) == 1 and map_size(c) == 3 and is_list(rs) ->
        {:ok, {read(:otype, a), read(:otype, b), Enum.map(rs, &read(:orule, &1))}}

      _ ->
        :error
    end
  catch
    :invalid_certificate -> :error
  end

  def encode_omega({a, b, rs}) do
    JSON.encode!(%{
      omega: %{
        lhs: write(:otype, a),
        rhs: write(:otype, b),
        proof: Enum.map(rs, &write(:orule, &1))
      }
    })
  end

  defp levels_json({i, a, b, rs}) do
    %{
      level: write(:nat, i),
      lhs: write(:htype, a),
      rhs: write(:htype, b),
      proof: Enum.map(rs, &write(:hrule, &1))
    }
  end

  def encode_foundation(b), do: JSON.encode!(write(:foundation, b))

  defp foundation_json({cs, {a, b, rs}}) do
    %{
      prior: Enum.map(cs, &legacy_json/1),
      main: %{
        lhs: write(:ftype, a),
        rhs: write(:ftype, b),
        proof: Enum.map(rs, &write(:frule, &1))
      }
    }
  end

  defp read_certificate(%{"lhs" => a, "rhs" => b, "proof" => rs} = m)
       when map_size(m) == 3 and is_list(rs),
       do: {read(:type, a), read(:type, b), Enum.map(rs, &read(:rule, &1))}

  defp read_certificate(_), do: throw(:invalid_certificate)

  defp walk(_, tag, _) when is_atom(tag), do: tag

  defp walk(kind, node, table) do
    [tag | args] = Tuple.to_list(node)
    schema = Map.fetch!(@write, {kind, tag})
    args = Enum.zip_with(schema, args, fn {_, t}, x -> resolve(t, x, table) end)
    List.to_tuple([tag | args])
  end

  @with_type_args [:ann, :fact, :horder, :hbinder, :bridge, :hmap, :hpair, :calculation]

  defp resolve(kind, {:var, i}, table) when kind in [:type, :htype] and is_map_key(table, i),
    do: Map.fetch!(table, i)

  defp resolve(kind, _, _) when kind in [:type, :htype], do: throw(:invalid_certificate)
  defp resolve(:types, ts, table), do: Enum.map(ts, &resolve(:type, &1, table))
  defp resolve(:htypes, ts, table), do: Enum.map(ts, &resolve(:htype, &1, table))
  defp resolve(kind, t, table) when kind in @with_type_args, do: walk(kind, t, table)
  defp resolve(_, t, _), do: t

  defp read(kind, object) when is_map_key(@records, kind) and is_map(object) do
    fields = Map.fetch!(@records, kind)
    if map_size(object) != length(fields), do: throw(:invalid_certificate)

    Map.new(fields, fn {name, type} ->
      {name, read(type, Map.get(object, Atom.to_string(name)))}
    end)
  end

  defp read(:vctors, xs) when is_list(xs), do: Enum.map(xs, &read(:vctor, &1))
  defp read(:vbranches, xs) when is_list(xs), do: Enum.map(xs, &read(:vbranch, &1))

  defp read(:ocert, %{"lhs" => a, "rhs" => b, "proof" => rs} = c)
       when map_size(c) == 3 and is_list(rs),
       do: {read(:otype, a), read(:otype, b), Enum.map(rs, &read(:orule, &1))}

  defp read(:packed, %{"nodes" => nodes, "root" => c} = m)
       when map_size(m) == 2 and is_list(nodes),
       do: {read(:htypes, nodes), read_levels(c)}

  defp read(:foundation, %{"prior" => cs, "main" => c} = m) when map_size(m) == 2 and is_list(cs),
    do: {Enum.map(cs, &read_certificate/1), read_main(c)}

  defp read(:values, vs) when is_list(vs), do: Enum.map(vs, &read(:val, &1))
  defp read(:htypes, ts) when is_list(ts), do: Enum.map(ts, &read(:htype, &1))
  defp read(:patterns, ts) when is_list(ts), do: Enum.map(ts, &read(:pattern, &1))
  defp read(:otypes, ts) when is_list(ts), do: Enum.map(ts, &read(:otype, &1))
  defp read(:ftypes, ts) when is_list(ts), do: Enum.map(ts, &read(:ftype, &1))
  defp read(:types, ts) when is_list(ts), do: Enum.map(ts, &read(:type, &1))
  defp read(:bool, b) when is_boolean(b), do: b
  defp read(:nat, n) when is_integer(n) and n >= 0, do: n
  defp read(:string, s) when is_binary(s), do: s

  defp read(kind, s) when is_binary(s) do
    case Map.get(@read, {kind, s}) do
      {tag, []} -> tag
      _ -> throw(:invalid_certificate)
    end
  end

  defp read(kind, node) when map_size(node) == 1 do
    [{name, fields}] = Map.to_list(node)

    case Map.get(@read, {kind, name}) do
      {tag, [_ | _] = args} when length(args) == map_size(fields) ->
        values = for {k, t} <- args, do: read(t, Map.get(fields, k))
        List.to_tuple([tag | values])

      _ ->
        throw(:invalid_certificate)
    end
  end

  defp read(_, _), do: throw(:invalid_certificate)

  @doc "Serialize a proof search request. This is separate from the certificate format."
  def query(height, fuel, goal)
      when is_integer(height) and height >= 0 and is_integer(fuel) and fuel >= 0,
      do: JSON.encode!(%{height: height, fuel: fuel, goal: write(:cgoal, goal)})

  @doc "Supply candidate equations. Each proof is replayed at its point of use."
  def query(height, fuel, goal, equations)
      when is_integer(height) and height >= 0 and is_integer(fuel) and fuel >= 0 and
             is_list(equations) do
    rules =
      Enum.map(equations, fn {x, y, steps} ->
        %{
          lhs: write(:cexpr, x),
          rhs: write(:cexpr, y),
          proof: Enum.map(steps, &write(:vrule, &1))
        }
      end)

    JSON.encode!(%{height: height, fuel: fuel, goal: write(:cgoal, goal), equations: rules})
  end

  @doc "Check a literal before erasing a proof that contains it."
  def value?(v), do: matches_schema?(:val, v)

  @doc "Validate embedded algebra syntax, including all runtime literals."
  def expression?(t), do: matches_schema?(:otype, t)

  defp matches_schema?(kind, v) do
    read(kind, write(kind, v) |> JSON.encode!() |> JSON.decode!()) === v
  rescue
    _ -> false
  catch
    :invalid_certificate -> false
  end

  def encode(c), do: JSON.encode!(legacy_json(c))

  defp legacy_json({a, b, rs}) do
    %{
      lhs: write(:type, a),
      rhs: write(:type, b),
      proof: Enum.map(rs, &write(:rule, &1))
    }
  end

  @doc "Store each distinct type node once, with children before parents."
  def encode_shared({a, b, rs}) do
    {x, table} = intern(:type, a, {%{}, []})
    {y, table} = intern(:type, b, table)
    {steps, {_, nodes}} = Enum.map_reduce(rs, table, &visit(:rule, &1, &2))

    JSON.encode!(%{
      nodes: write(:types, Enum.reverse(nodes)),
      root: %{
        lhs: write(:type, x),
        rhs: write(:type, y),
        proof: Enum.map(steps, &write(:rule, &1))
      }
    })
  end

  defp intern(kind, t, {ids, _} = table) when kind in [:type, :htype] and is_map_key(ids, t),
    do: {Map.fetch!(ids, t), table}

  defp intern(kind, t, table) when kind in [:type, :htype] do
    {node, {ids, nodes}} = visit(kind, t, table)
    ref = {:var, map_size(ids)}
    {ref, {Map.put(ids, t, ref), [node | nodes]}}
  end

  defp intern(:types, ts, table), do: Enum.map_reduce(ts, table, &intern(:type, &1, &2))
  defp intern(:htypes, ts, table), do: Enum.map_reduce(ts, table, &intern(:htype, &1, &2))
  defp intern(kind, t, table) when kind in @with_type_args, do: visit(kind, t, table)
  defp intern(_, t, table), do: {t, table}

  defp visit(_, tag, table) when is_atom(tag), do: {tag, table}

  defp visit(kind, node, table) do
    [tag | args] = Tuple.to_list(node)
    schema = Map.fetch!(@write, {kind, tag})
    true = length(args) == length(schema)

    {args, table} =
      Enum.map_reduce(Enum.zip(schema, args), table, fn {{_, t}, x}, state ->
        intern(t, x, state)
      end)

    {List.to_tuple([tag | args]), table}
  end

  defp write(kind, object) when is_map_key(@records, kind) and is_map(object) do
    fields = Map.fetch!(@records, kind)
    true = map_size(object) == length(fields)
    Map.new(fields, fn {name, type} -> {name, write(type, Map.fetch!(object, name))} end)
  end

  defp write(:vctors, xs) when is_list(xs), do: Enum.map(xs, &write(:vctor, &1))
  defp write(:vbranches, xs) when is_list(xs), do: Enum.map(xs, &write(:vbranch, &1))

  defp write(:ocert, {a, b, rs}),
    do: %{
      lhs: write(:otype, a),
      rhs: write(:otype, b),
      proof: Enum.map(rs, &write(:orule, &1))
    }

  defp write(:packed, {nodes, c}), do: %{nodes: write(:htypes, nodes), root: levels_json(c)}
  defp write(:foundation, bundle), do: foundation_json(bundle)
  defp write(:values, vs) when is_list(vs), do: Enum.map(vs, &write(:val, &1))
  defp write(:htypes, ts) when is_list(ts), do: Enum.map(ts, &write(:htype, &1))
  defp write(:patterns, ts) when is_list(ts), do: Enum.map(ts, &write(:pattern, &1))
  defp write(:otypes, ts) when is_list(ts), do: Enum.map(ts, &write(:otype, &1))
  defp write(:ftypes, ts) when is_list(ts), do: Enum.map(ts, &write(:ftype, &1))
  defp write(:types, ts) when is_list(ts), do: Enum.map(ts, &write(:type, &1))
  defp write(:bool, b) when is_boolean(b), do: b
  defp write(:nat, n) when is_integer(n) and n >= 0, do: n
  defp write(:string, s) when is_binary(s), do: s
  defp write(_, tag) when is_atom(tag), do: Atom.to_string(tag)

  defp write(kind, tuple) do
    [tag | args] = Tuple.to_list(tuple)
    fields = Map.fetch!(@write, {kind, tag})
    true = length(args) == length(fields)
    %{tag => Map.new(Enum.zip(fields, args), fn {{k, t}, x} -> {k, write(t, x)} end)}
  end
end
