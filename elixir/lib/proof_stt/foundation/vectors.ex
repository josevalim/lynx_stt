defmodule ProofSTT.Foundation.Vectors do
  @moduledoc """
  Construct certificates for vectors indexed by their length. The
  recursor computes the length by calling itself on the tail.
  """
  alias ProofSTT.Foundation.Indexed
  import ProofSTT.Foundation.UniverseTypes
  import ProofSTT.Foundation.Types, only: [up: 1, inst: 2, sigma: 2, typed: 2, eqv: 2, inc: 2]
  import ProofSTT.Foundation.LevelProof, only: [hyp: 1, universal: 1, both: 2, trans: 3]
  import ProofSTT.Foundation.OmegaProof, only: [have_type: 3]
  import ProofSTT.Foundation.UniverseProof, only: [schema: 2, reflect: 3, zero: 0]

  @x {:var, 0}
  @y {:var, 1}
  @truth {:lit, nil}
  @top {:neg, :bot}
  @refl {:order, :refl}
  @one {:order, {:literal, nil}}
  @outer {:naming, :outer}
  @packet {:prod, @truth, @truth}

  defp nil_ctor, do: %{tag: "nil", fields: @truth, result: @truth, arity: :bot, request: @truth}
  defp fields, do: sigma(numbers(), numbers())

  defp cons_ctor,
    do: %{
      tag: "cons",
      fields: fields(),
      result: {:prod, @truth, left(@x)},
      arity: @truth,
      request: left(@y)
    }

  def declaration, do: %{indices: numbers(), constructors: [nil_ctor(), cons_ctor()]}

  def branches,
    do: [%{tag: "nil", rhs: @truth}, %{tag: "cons", rhs: {:prod, @truth, app(@x, @truth)}}]

  defp unit_intro, do: both(@one, reflect(@truth, @truth, @refl))
  defp form(r), do: [{:formation, names(), r}, @outer]

  defp first(i, j),
    do: [{:data, {:left, numbers(), numbers(), {:var, i}}}, have_type(j, {:var, i}, fields())]

  defp part(q, p, side), do: trans(q, p, [{:order, side}, @refl])
  defp member(t, a, p), do: [{:derived, :external}, part(typed(t, a), p, :right)]

  defp successor(t, p) do
    n = numbers()
    b = {:join, @truth, {:prod, @truth, @x}}
    fixed = [{:derived, {:fixed, b}}, {:derived, {:positive, b}}]
    roll = [{:derived, :external}, part(eqv(n, inst(b, n)), fixed, :right)]
    pair = [{:order, {:paired, @truth, t}}, @one, part(typed(t, n), p, :left)]
    sub = trans(inst(b, n), [{:order, :inr}, {:order, :prod}, @refl, member(t, n, p)], roll)
    both(pair, reflect({:prod, @truth, t}, n, sub))
  end

  def signature_proof do
    point = form({:literal, nil})
    z = both(point, universal(both(zero(), both(form(:empty), universal(zero())))))
    package = [form({:sigma, numbers(), numbers()}), form(:naturals), form(:naturals)]
    step = both(successor(left(@x), first(0, 0)), both(point, universal(first(1, 2))))
    c = both(package, universal(step))
    both(@outer, both(form(:naturals), both(z, both(c, @refl))))
  end

  defp prove(r, ps), do: schema({:indexed, declaration(), names(), r}, [signature_proof(), ps])
  defp no_children, do: lambda(:bot, @x)
  defp empty, do: Indexed.node_at(nil_ctor(), @truth, no_children())
  defp tail, do: lambda(@truth, empty())
  defp fiber(i), do: Indexed.at_index(declaration(), i)
  defp packet_intro, do: [{:data, {:pair, numbers(), numbers(), @truth, @truth}}, zero(), zero()]

  defp nil_intro do
    children = [
      {:map, {:intro, :bot, fiber(@truth), @x}},
      {:naming, {:smallOf, names(), :bot}},
      form(:empty),
      {:order, {:empty, @x}},
      hyp(0),
      hyp(1)
    ]

    prove({:intro, nil_ctor(), @truth, no_children()}, [unit_intro(), children])
  end

  defp tail_intro do
    beta = [{:data, {:betaL, @truth, @truth}}, @one, @one]
    p = eqv(left(@packet), @truth)
    reverse = both(part(p, beta, :right), part(p, beta, :left))

    [
      {:map, {:intro, @truth, fiber(left(@packet)), empty()}},
      {:naming, {:smallOf, names(), @truth}},
      form({:literal, nil}),
      {:data, {:cast, fiber(@x), @truth, left(@packet), empty()}},
      reverse,
      elem(nil_intro(), 3)
    ]
  end

  defp recursive_result do
    b = {:iUnion, app({:var, 2}, @x), numbers()}

    p = [
      {:map, {:apply, @truth, b, @x, @truth}},
      have_type(0, @x, pi_space(@truth, b)),
      unit_intro()
    ]

    t = inst(b, @truth)
    y = app(@x, @truth)

    both(
      part(typed(y, t), p, :left),
      reflect(y, numbers(), trans(t, member(y, t, p), [{:bind, :unionL}, @refl]))
    )
  end

  defp steps do
    for p <- [zero(), successor(app(@x, @truth), recursive_result())],
        do: universal(universal(universal(p)))
  end

  defp induction do
    target = {:prod, {:prod, numbers(), @top}, @top}
    len = {:prod, @truth, left(@y)}
    cons = member(len, numbers(), successor(left(@y), first(1, 2)))

    cases =
      for {k, p} <- [{nil_ctor(), :numeral}, {cons_ctor(), cons}] do
        label = {:prod, k.result, {:prod, {:lit, {:atom, k.tag}}, @x}}

        universal(
          universal(
            reflect({:prod, up(label), @x}, target, [
              {:order, :prod},
              {:order, :prod},
              p,
              {:order, :top},
              {:order, :top}
            ])
          )
        )
      end

    prove({:induct, inc(@x, target)}, cases)
  end

  def beta do
    prove({:beta, numbers(), branches(), cons_ctor(), @packet, tail()}, [
      packet_intro(),
      tail_intro(),
      steps()
    ])
  end

  @doc "Every length computed by recursion agrees with the index stored on that vector."
  def correct do
    d = declaration()

    ProofSTT.Foundation.Types.every(
      Indexed.all(d),
      eqv(Indexed.run(d, branches(), @x), left(left(@x)))
    )
  end

  @doc "Expected source judgments for the declared family and the length function."
  def judgments do
    d = declaration()
    bs = branches()
    k = cons_ctor()
    t = {:core, Indexed.node_at(k, @packet, tail())}
    at_one = {:core, {:box, fiber(inst(k.result, @packet))}}
    a = {:core, {:box, Indexed.all(d)}}
    b = {:core, {:box, numbers()}}
    f = {:core, Indexed.recursor(d, bs)}
    app = {:apply, 1, f, t}
    rhs = {:core, Indexed.rhs(d, bs, k, @packet, tail())}

    %{
      "vectorType" => {:form, at_one, 1},
      "vector" => {:typed, t, at_one},
      "lengthFn" => {:typed, f, {:pi, 1, a, b}},
      "lengthApp" => {:typed, app, b},
      "lengthAppType" => {:form, b, 1},
      "lengthBeta" => {:convert, app, rhs}
    }
  end

  @doc "Use the proved index equation as a conversion inside a pair."
  def conversion do
    k = cons_ctor()
    t = Indexed.node_at(k, @packet, tail())
    x = {:core, left(left(t))}
    y = {:core, inst(k.result, @packet)}
    goal = {:convert, {:pair, {:point, nil}, x}, {:pair, {:point, nil}, y}}
    {[], @truth, _, proof} = Map.fetch!(examples(), "vecIndexEq")
    {goal, {x, y, proof}}
  end

  def examples do
    t = Indexed.node_at(cons_ctor(), @packet, tail())
    i = inst(cons_ctor().result, @packet)
    cons = prove({:intro, cons_ctor(), @packet, tail()}, [packet_intro(), tail_intro()])
    without_index = elem(prove({:forget, t, i}, elem(cons, 3)), 3)
    proj = [{:data, {:left, numbers(), numbers(), @packet}}, packet_intro()]

    idx = [
      {:order, {:paired, @truth, left(@packet)}},
      @one,
      part(typed(left(@packet), numbers()), proj, :left)
    ]

    %{
      "vecForm" => prove(:form, []),
      "vecFiber" => prove({:fiber, @truth}, zero()),
      "vecMonotone" => prove(:increasing, []),
      "vecUnfold" => prove(:unfold, []),
      "vecNil" => nil_intro(),
      "vecCons" => cons,
      "vecIndex" => prove({:index, t}, without_index),
      "vecIndexEq" => prove({:indexEq, t, i}, [elem(cons, 3), idx]),
      "vecInduction" => induction(),
      "vecLength" => prove({:function, numbers(), branches()}, steps()),
      "vecCompute" => prove({:compute, numbers(), branches(), t}, [without_index, steps()]),
      "vecBeta" => beta()
    }
  end
end
