defmodule ProofSTT.Foundation.UniverseProof do
  @moduledoc """
  Construct explicit proof streams. Every example can be replayed
  against its expanded claim on either checker. The integer argument
  to identity/1 is the universe of input types.
  """
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Universes, Types, Plan, Search}
  import ProofSTT.Foundation.UniverseProgram
  import ProofSTT.Foundation.LevelProof, only: [hyp: 1, universal: 1, both: 2, trans: 3]
  import ProofSTT.Foundation.OmegaProof, only: [have_type: 3]
  import ProofSTT.Foundation.UniverseTypes
  import ProofSTT.Foundation.Types, only: [up: 1, typed: 2, inc: 2, every: 2, atom: 1]
  import ProofSTT.Foundation.OmegaTypes, only: [select: 2]

  @x {:var, 0}
  @truth {:lit, nil}
  @refl {:order, :refl}

  def proof(p, steps, height \\ 0), do: {levels(height), @truth, p, List.flatten(steps)}

  def export(c) do
    text = Wire.encode_universes(c)
    :accepted = Universes.check(text)
    text
  end

  def schema(rule, steps \\ [], height \\ 0) do
    {title, _} = Universes.schema(rule, 0, [])
    proof(title, [rule, steps], height)
  end

  def reflect(x, y, rs), do: [{:derived, {:internal, x, y}}, rs]
  def close(0), do: [{:naming, {:least, :bot}}, reflect(:bot, names(), {:order, :bot})]
  def close(k) when k > 0, do: [{:naming, {:grow, inner(k - 1)}}, close(k - 1)]

  @doc "Every numerical index denotes a hereditary universe, including after any collapse."
  def all_layers do
    rule = {:layer, {:index, @x}}
    {p, _} = Universes.schema(rule, 1, [])
    proof(every(numbers(), p), universal([rule, have_type(0, @x, numbers())]))
  end

  @doc "Prove the internal semantics at a variable level in every hereditary universe."
  def relative(op) when op in [:cut, :room] do
    rule = {:layer, {op, {:var, 1}, @x}}
    {p, _} = Universes.schema(rule, 2, [])

    schema(
      {:layer, {:forallIntro, every(numbers(), p)}},
      universal([rule, hyp(2), have_type(0, @x, numbers())])
    )
  end

  @doc "Lift every subset of an entire lower domain using evidence for the next layer."
  def lift_domain(i \\ 0) when is_integer(i) and i >= 0 do
    d = inner(i)
    a = ProofSTT.Foundation.UniverseStrata.domain(d)

    schema(
      {:layer, {:lift, d, larger(d), a}},
      [heredity(i), heredity(i + 1), {:naming, {:next, d}}, hyp(i), reflect(a, a, @refl)],
      i + 1
    )
  end

  defp heredity(0), do: {:layer, :start}
  defp heredity(i), do: [{:layer, {:grow, inner(i - 1)}}, heredity(i - 1)]

  @doc "Interpret a closed expression quoted at a smaller level."
  def read_in(t, i \\ 0) when is_integer(i) and i >= 0 do
    schema({:reflect, {:read, inner(i), t}}, [heredity(i), hyp(i)], i + 1)
  end

  @doc "Prove the equivalence between a reflected question and a lower-model inclusion."
  def truth_test(a, b, i \\ 0) when is_integer(i) and i >= 0 do
    schema({:reflect, {:test, inner(i), a, b}}, [heredity(i), hyp(i)], i + 1)
  end

  @doc "Quote a checked runtime inclusion. The full runtime proof is a subgoal."
  def reflect_program({_, {a, b, _}} = bundle, i \\ 0) when is_integer(i) and i >= 0 do
    true = ProofSTT.Foundation.Checker.valid?(bundle)

    schema(
      {:reflect, {:direct, inner(i), a, b}},
      [heredity(i), hyp(i), reflect(base(a), base(b), {:lower, {:runtime, bundle}})],
      i + 1
    )
  end

  @doc "Use a checked runtime dependent contract to type its mathematical graph."
  def graph({_, {{:lit, f}, _, _}} = bundle, a, b) do
    schema({:program, {:table, {:lit, f}, base(a), base(b)}}, [
      {:program, {:dependent, f, a, b}},
      {:lower, {:runtime, bundle}}
    ])
  end

  defp copy_contract do
    a = Types.list_of(Types.top())
    p = {:applyDep, {:recList, Types.top(), @x, nil, {:cons, {:var, 1}, @x}}, @x, @x}
    f = {:closure, Plan.erase(p), []}
    {:ok, text} = Search.prove({:lit, f}, Types.pi(a, @x), steps: [{:call, {:program, a, p}}])
    {:ok, c} = Wire.decode_foundation(text)
    {f, a, c}
  end

  @doc "Quote the list-copying theorem in the first hereditary universe."
  def reflect_copy do
    {_, _, bundle} = copy_contract()
    reflect_program(bundle)
  end

  @doc "Show that structural recursion copying a list implements the mathematical identity."
  def copy do
    {f, a, c} = copy_contract()

    schema({:program, {:specify, {:lit, f}, base(a), base(@x), @x}}, [
      {:program, {:dependent, f, a, @x}},
      {:lower, {:runtime, c}},
      hyp(0),
      {:order, :right},
      @refl
    ])
  end

  @doc "A total mathematical function that no closure realizes."
  def diagonal do
    u = Types.funs()
    s = output(@x, @x)
    p = nil
    q = {:atom, "ok"}
    t = flip(s, p, q)

    {[], _, a, h} =
      schema({:map, {:intro, u, {:join, {:lit, p}, {:lit, q}}, t}}, [
        {:naming, {:smallOf, names(), u}},
        {:formation, names(), {:arr, :bot, :bot}},
        {:naming, :outer},
        {:program, {:branch, s, p, q}}
      ])

    {[], _, b, k} =
      schema({:program, {:separate, u, t}}, [
        @refl,
        {:program, {:flip, s, p, q}},
        {:order, :apart}
      ])

    proof({:meet, a, b}, both(h, k))
  end

  defp decode(i, k, x), do: [{:naming, {:read, inner(i), x}}, close(i), have_type(k, x, inner(i))]

  @doc "λ X:Uᵢ. λ x:El X. x"
  def identity(i \\ 0) do
    d = inner(i)
    a = read_set(@x)
    p = typed(lambda(d, lambda(a, @x)), pi_space(d, pi_space(a, up(a))))

    proof(
      p,
      [
        {:map, {:intro, d, pi_space(a, up(a)), lambda(a, @x)}},
        hyp(i),
        {:map, {:intro, a, up(a), @x}},
        {:naming, {:smallOf, d, a}},
        decode(i, 0, @x),
        have_type(0, @x, up(a))
      ],
      i + 1
    )
  end

  @doc "Name the type of polymorphic identity in the next universe."
  def space(i \\ 0) do
    d = inner(i)
    e = larger(d)
    a = read_set(@x)
    seed = {:join, d, {:box, d}}

    lower =
      trans(seed, [{:order, :inl}, @refl], [{:derived, :external}, {:naming, {:contains, seed}}])

    proof(
      named(e, pi_space(d, pi_space(a, up(a)))),
      [
        {:formation, e, {:pi, d, pi_space(a, up(a))}},
        close(i + 1),
        {:naming, {:next, d}},
        hyp(i),
        {:naming, {:move, d, e, pi_space(a, up(a))}},
        reflect(d, e, lower),
        {:formation, d, {:pi, a, up(a)}},
        close(i),
        decode(i, 0, @x),
        decode(i, 2, {:var, 1})
      ],
      i + 1
    )
  end

  defp form(r, steps \\ []), do: [{:formation, names(), r}, {:naming, :outer}, steps]
  defp sm(t, r, steps), do: [{:naming, {:smallOf, names(), t}}, form(r, steps)]
  @doc "All naturals identified, with a representative-independent computation."
  def quotient(op) do
    alias ProofSTT.Foundation.Quotients, as: Q
    a = numbers()
    r = Types.top()
    q = Q.rep(a, r, @truth)
    small = sm(a, :naturals, [])
    number = fn v -> both({:order, {:literal, v}}, reflect({:lit, v}, a, :numeral)) end
    zero = number.(nil)

    agree = [
      {:classes, {:respect, a, r, @truth}},
      both(reflect(@truth, @truth, @refl), reflect(@truth, @truth, @refl))
    ]

    intro = [{:classes, {:intro, a, r, @truth}}, small, zero]

    case op do
      :form ->
        schema({:classes, {:form, names(), a, r}}, [{:naming, :outer}, form(:naturals)])

      :identify ->
        schema(
          {:classes, {:identify, a, r, @truth, {:lit, {:cons, nil, nil}}}},
          [zero, number.({:cons, nil, nil}), {:order, :top}]
        )

      :intro ->
        proof(typed(q, Q.quotient(a, r)), intro)

      :respect ->
        proof(Q.respects(a, r, @truth), agree)

      :induct ->
        member = typed(Q.rep(a, r, @x), Q.quotient(a, r))

        schema(
          {:classes, {:induct, a, r, Types.single(@x)}},
          trans(member, [{:classes, {:intro, a, r, @x}}, small, have_type(0, @x, a)], [
            {:order, :left},
            @refl
          ])
        )

      :elim ->
        schema({:classes, {:elim, a, r, a, @truth, q}}, [agree, intro, zero])

      :beta ->
        schema({:classes, {:beta, a, r, @truth, @truth}}, [small, agree, zero])
    end
  end

  def label, do: {:join, @truth, atom("branch")}
  def slots, do: select(inc(@x, atom("branch")), numbers())

  defp label_steps, do: [form({:literal, nil}), form({:literal, {:atom, "branch"}})]
  defp slot_steps, do: [form(:naturals), {:bind, :unionL}, @refl]

  @doc "The countably branching W-type is small."
  def trees do
    a = label()
    b = slots()

    proof(
      named(names(), w(a, b)),
      form({:w, a, b}, [
        form({:join, @truth, atom("branch")}, label_steps()),
        form({:sub, b, numbers()}, slot_steps())
      ])
    )
  end

  def tree_induction do
    a = label()
    b = slots()
    target = {:prod, a, {:neg, :bot}}

    proof(every(w(a, b), inc(@x, target)), [
      {:tree, {:induct, a, b, inc(@x, target)}},
      reflect({:prod, {:var, 1}, @x}, target, [{:order, :prod}, hyp(3), {:order, :top}])
    ])
  end

  defp step(a), do: universal(universal(universal(have_type(4, {:var, 2}, a))))

  @doc "Produce a total function returning the label of the root."
  def root_function do
    a = label()
    b = slots()
    s = {:var, 2}

    proof(typed({:box, w_graph(a, b, s)}, pi_space(w(a, b), a)), [
      {:tree, {:function, a, b, a, s}},
      sm(a, {:join, @truth, atom("branch")}, label_steps()),
      sm(b, {:sub, b, numbers()}, slot_steps()),
      step(a)
    ])
  end

  def zero, do: both({:order, {:literal, nil}}, reflect(@truth, numbers(), :numeral))
  defp none, do: sm(:bot, :empty, [])

  defp no_children,
    do: [
      {:map, {:intro, :bot, w(numbers(), :bot), @x}},
      none(),
      {:order, {:empty, @x}},
      hyp(0),
      hyp(1)
    ]

  def leaf,
    do:
      schema({:tree, {:intro, numbers(), :bot, @truth, lambda(:bot, @x)}}, [zero(), no_children()])

  def compute do
    n = numbers()
    {_, _, _, rs} = leaf()

    schema({:tree, {:compute, n, :bot, n, {:var, 2}, {:prod, @truth, lambda(:bot, @x)}}}, [
      none(),
      step(n),
      rs
    ])
  end

  def beta do
    n = numbers()

    schema({:tree, {:beta, n, :bot, n, {:var, 2}, @truth, lambda(:bot, @x)}}, [
      none(),
      step(n),
      zero(),
      no_children()
    ])
  end
end
