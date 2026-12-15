defmodule ProofSTT.Foundation.LevelProof do
  @moduledoc """
  Generate portable higher-level derivations. The checker receives only
  the two terms, the level and the flattened list of elementary steps.
  """
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.{Calculation, Levels, Higher}
  import ProofSTT.Foundation.Ranked
  @x {:var, 0}
  @z {:var, 1}
  @refl {:order, :refl}
  @one {:bridge, {:literal, nil}}

  def proof(i, a, b, steps), do: {i, a, b, List.flatten(steps)}

  def export(c) do
    text = Wire.encode_levels(c)
    :accepted = Levels.check(text)
    text
  end

  def hyp(n), do: {:order, {:hyp, n}}
  def trans(x, p, q), do: [{:order, {:trans, x}}, p, q]
  def cut(i, x, y, p, q), do: [{:order, {:cut, i, x, y}}, p, q]
  def both(p, q), do: [{:order, :both}, p, q]
  def generalize(p), do: both(@refl, [{:bind, :allR}, p])
  def universal(p), do: both(@refl, [{:bind, :interR}, p])
  def witness(x, s, m, p), do: [{:bind, {:unionR, x}}, s, m, p]

  def typed_proof(i, x, a, s, m), do: both(s, reflect(i, x, a, m))

  def pair_in(i, j, a, b, x, y, hx, hy), do: [{:pair, i, j, {:intro, a, b, x, y}}, hx, hy]
  def pair_out(i, j, a, b, p, hp), do: [{:pair, i, j, {:elim, a, b, p}}, hp]
  def pair_beta(i, j, x, y, sx, sy), do: [{:pair, i, j, {:beta, x, y}}, sx, sy]
  def pair_eta(i, j, a, b, p, hp), do: [{:pair, i, j, {:eta, a, b, p}}, hp]

  @doc "Open a package and recover a point in the type carried by its first projection."
  def unpack(i) do
    a = universe(i)
    b = decode_set(i, @x)
    sigma = mixed_sum(i + 1, i, a, b)
    x = first(i + 1, i, @x)
    y = second(i + 1, i, @x)
    claim = {:meet, typed(i + 1, x, a), typed(i, y, decode_set(i, x))}
    hp = typed_proof(i + 1, @x, sigma, hyp(0), hyp(1))
    proof(0, truth(), every(i + 1, sigma, claim), universal(pair_out(i + 1, i, a, b, @x, hp)))
  end

  def lambda_in(i, j, a, b, t, s, m), do: [{:map, i, j, {:intro, a, b, t}}, s, m]

  def lambda_typed(i, j, a, b, t, s, m) do
    k = max(i, j)
    boxed = {:bridge, {:boxed, k, mixed_sum(i, j, a, t)}}

    typed_proof(
      k + 1,
      lambda(i, j, a, t),
      mixed_pi(i, j, a, b),
      boxed,
      lambda_in(i, j, a, b, t, s, m)
    )
  end

  def application(i, j, a, b, f, x, hf, hx),
    do: [{:map, i, j, {:apply, a, b, f, x}}, hf, hx]

  def beta(i, j, a, t, x, hx), do: [{:map, i, j, {:beta, a, t, x}}, hx]
  def eta(i, j, a, b, f, hf), do: [{:map, i, j, {:eta, a, b, f}}, hf]

  @doc "One mathematical identity for each boxed type at level i."
  def polymorphic(i) do
    d = decode_set(i, @x)
    f = lambda(i, i, d, @x)
    p = pi_space(i, d, @x)
    inner = lambda_in(i, i, d, @x, @x, hyp(0), @refl)
    single = {:bridge, {:boxed, i, sigma(i, d, @x)}}
    j = i + 1

    proof(
      j + 1,
      lambda(j, j, universe(i), f),
      pi_space(j, universe(i), p),
      lambda_in(j, j, universe(i), p, f, single, inner)
    )
  end

  def reflect(i, x, y, h) do
    both(
      @refl,
      cut(i, x, y, h, [
        {:order, :disjoint},
        {:bind, :unionL},
        {:order, {:empty, i, @x}},
        hyp(0),
        trans(diff(up(x), up(y)), hyp(1), [{:order, :contra}, hyp(2)])
      ])
    )
  end

  def read(i, x, y, h) do
    p = squash(i, diff(up(x), up(y)))

    cut(0, truth(), inc(i, x, y), h, [
      {:order, {:split, i, x, y}},
      hyp(0),
      {:order, {:empty, 0, truth()}},
      @one,
      trans(
        diff(p, p),
        both(
          witness(@x, hyp(0), hyp(1), @refl),
          trans(inc(i, up(x), up(y)), hyp(2), [{:order, :right}, @refl])
        ),
        [{:order, :contra}, @refl]
      )
    ])
  end

  def select_r(p), do: witness(truth(), @one, both(@refl, p), @refl)
  def power_r(i, a, b, p), do: [{:bind, {:exR, a}}, select_r(reflect(i, a, b, p))]

  def selected(p) do
    q = {:meet, truth(), p}

    trans(
      q,
      trans(
        @x,
        [
          {:order, :unique},
          @one,
          hyp(0),
          trans(q, hyp(1), [{:order, :left}, @refl])
        ],
        hyp(1)
      ),
      [{:order, :right}, @refl]
    )
  end

  def decode_l(i, a) do
    y = a |> up() |> up() |> box()

    [
      {:bind, :exL},
      {:bind, :unionL},
      {:bridge, :unbox},
      read(i + 1, box(@z), y, selected(member(i, @z, y)))
    ]
  end

  def decode_r(i, a), do: [{:bind, {:exR, a}}, select_r(reflect(i + 1, box(a), box(a), @refl))]

  def round_trip(i) do
    u = decode_set(i, box(@x))

    proof(
      0,
      truth(),
      every_type(i, eqv(i, u, @x)),
      generalize(both(reflect(i, u, @x, decode_l(i, @x)), reflect(i, @x, u, decode_r(i, @x))))
    )
  end

  def import_base({_, {a, b, _}} = c), do: proof(0, base(a), base(b), [{:bridge, {:base, c}}])
  defp proj_left(x, y, h), do: trans({:meet, x, y}, h, [{:order, :left}, @refl])
  defp proj_right(x, y, h), do: trans({:meet, x, y}, h, [{:order, :right}, @refl])
  defp contradiction(p, h, k), do: trans(diff(p, p), both(h, k), [{:order, :contra}, @refl])
  defp unique(s, t, h), do: [{:order, :unique}, s, t, h]
  defp split(i, x, y, p, q), do: [{:order, {:split, i, x, y}}, p, q]
  defp explode(i, x, s, k), do: [{:order, {:empty, i, x}}, s, k]

  defp negative(p),
    do: trans(@x, unique(@one, hyp(0), proj_left(truth(), {:neg, up(p)}, hyp(1))), hyp(1))

  defp intro_not(p, h), do: split(0, truth(), p, trans(:bot, h, {:order, :bot}), negative(p))

  defp away(i, p, x, s, n) do
    f = {:meet, single(i, x), not_p(inst(p, x))}
    y = up(up(x))
    px = up(up(inst(p, x)))
    sy = proj_left(single(i, y), not_p(px), hyp(5))
    yz = unique(sy, hyp(3), hyp(0))

    pz =
      proj_right(
        truth(),
        up(p),
        trans(@x, unique(@one, hyp(1), proj_left(truth(), up(p), hyp(2))), hyp(2))
      )

    at_y = trans(up(p), pz, [{:order, {:replace, i, under(under(p)), @z, y}}, hyp(0), yz])
    no = proj_right(truth(), {:neg, px}, proj_right(single(i, y), not_p(px), hyp(5)))
    eq = explode(0, truth(), @one, contradiction(px, at_y, no))

    ne =
      trans(
        @x,
        unique(hyp(4), hyp(0), proj_left(up(@z), {:neg, up(y)}, hyp(1))),
        proj_right(up(@z), {:neg, up(y)}, hyp(1))
      )

    cut(0, truth(), f, both(s, n), [{:bind, :unionL}, {:bind, :unionL}, split(i, @z, y, eq, ne)])
  end

  defp diagonal(i, r), do: inc(i, {:prod, @x, @x}, up(r))
  defp missing(i, r), do: {:neg, collect(i, diagonal(i, r))}

  @doc "Every binary relation misses some subset as a row."
  def cantor(i) do
    d = missing(i, @z)
    f = fiber(i, @z, @x)
    p = inc(i, {:prod, @x, @x}, @z)
    row = witness(@x, hyp(2), {:order, :top}, select_r(hyp(0)))
    fd = read(i, f, d, proj_right(inc(i, d, f), inc(i, f, d), hyp(1)))

    yes =
      explode(i, @x, hyp(2), contradiction(collect(i, diagonal(i, @z)), row, trans(f, row, fd)))

    nd = away(i, diagonal(i, up(@z)), @z, hyp(3), negative(p))
    nf = away(i, inc(i, {:prod, up(@z), @x}, up(up(@z))), @z, hyp(3), negative(p))
    df = read(i, up(d), up(f), proj_left(inc(i, up(d), up(f)), inc(i, up(f), up(d)), hyp(2)))

    no =
      explode(
        i,
        @z,
        hyp(3),
        contradiction(up(f), trans(up(d), [{:order, :disjoint}, nd], df), [
          {:order, :disjoint},
          nf
        ])
      )

    h = intro_not(eqv(i, d, f), split(0, truth(), p, yes, no))
    goal = every_type(i, ex(i, every(i, top(), not_p(eqv(i, @z, fiber(i, {:var, 2}, @x))))))
    proof(0, truth(), goal, generalize([{:bind, {:exR, missing(i, @x)}}, universal(h)]))
  end

  defp vary({:var, n}, n, k), do: hyp(k)
  defp vary({:neg, a}, n, k), do: [{:order, :neg}, vary(a, n, k)]

  defp vary({op, a, b}, n, k) when op in [:prod, :arr],
    do: [{:order, op}, vary(a, n, k), vary(b, n, k)]

  defp vary({:join, a, b}, n, k),
    do: [{:order, :casesOf}, {:order, :inl}, vary(a, n, k), {:order, :inr}, vary(b, n, k)]

  defp vary({:meet, a, b}, n, k),
    do: both([{:order, :left}, vary(a, n, k)], [{:order, :right}, vary(b, n, k)])

  defp vary({:all, _, b}, n, k), do: [{:bind, :allR}, {:bind, {:allL, @x}}, vary(b, n + 1, k)]

  defp vary({:iUnion, _, a, b}, n, k),
    do: [{:bind, :unionMono}, vary(a, n, k), vary(b, n + 1, k + 2)]

  defp vary(_, _, _), do: @refl

  def mono(i, t, x, y, h) do
    if !positive?(t), do: raise(ArgumentError, "mixed variance requires a monotonicity proof")
    cut(i, x, y, h, vary(t, 0, 0))
  end

  def least(i, t, inv, h) do
    step = inst(t, inv)
    s = select(inc(i, step, inv), top())

    no =
      trans(diff(top(), s), both({:order, :top}, @refl), [
        {:order, :contra},
        select_r(reflect(i, step, inv, h))
      ])

    [{:bind, {:allL, inv}}, {:order, :casesOf}, trans(:bot, no, {:order, :bot}), @refl]
  end

  def fold(i, t) do
    small = least(i, under(t), @x, hyp(0))
    yes = [{:order, :inr}, trans(t, mono(i, under(t), up(mu(i, t)), @x, small), hyp(0))]
    q = squash(i, diff(up(up(t)), up(@z)))
    z = witness(@z, hyp(2), hyp(3), @refl)

    no = [
      {:order, :inl},
      {:order, :disjoint},
      {:bind, :unionL},
      explode(
        0,
        truth(),
        @one,
        contradiction(q, z, proj_right(truth(), {:neg, q}, selected(not_p(q))))
      )
    ]

    [{:bind, :allR}, split(i, t, @x, yes, no)]
  end

  def unroll(i, t) do
    step = inst(t, mu(i, t))
    least(i, t, step, mono(i, t, step, mu(i, t), fold(i, t)))
  end

  def induction(i, t, inv, step) do
    bound = {:meet, mu(i, t), inv}
    u = mono(i, t, bound, mu(i, t), [{:order, :left}, @refl])
    closed = trans(inst(t, mu(i, t)), u, fold(i, t))
    proj_right(mu(i, t), inv, least(i, t, bound, both(closed, step)))
  end

  def lists(i) do
    t = {:join, box(:bot), {:prod, universe(i), @x}}
    u = {:join, box(:bot), {:prod, top(), @x}}
    inv = mu(i + 1, u)

    step =
      trans(
        inst(u, inv),
        [
          {:order, :casesOf},
          {:order, :inl},
          @refl,
          {:order, :inr},
          {:order, :prod},
          {:order, :top},
          {:order, :right},
          @refl
        ],
        fold(i + 1, u)
      )

    proof(i + 1, mu(i + 1, t), inv, induction(i + 1, t, inv, step))
  end

  @doc "Discharge a proposition introduced as the newest inclusion hypothesis."
  def introduce(p, h),
    do: split(0, truth(), p, [{:order, :inr}, h], [{:order, :inl}, negative(p)])

  def extract(i, p, x, s, m) do
    q = collect(i, p)
    fact = typed(i, x, q)
    singleton = proj_left(single(i, up(x)), inc(i, up(x), up(q)), hyp(2))
    inside = read(i, up(x), up(q), proj_right(single(i, up(x)), inc(i, up(x), up(q)), hyp(2)))
    outside = away(i, under(p), up(x), singleton, negative(inst(p, x)))
    no = explode(i, up(x), singleton, contradiction(up(x), @refl, trans(up(q), inside, outside)))
    cut(0, truth(), fact, both(s, reflect(i, x, q, m)), split(0, truth(), inst(p, x), hyp(0), no))
  end

  def mp(p, q, h, k) do
    arrow = imp(p, q)
    m = trans(truth(), [{:order, :left}, @refl], proj_right(arrow, p, hyp(0)))
    bad = trans(:bot, contradiction(p, m, [{:order, :right}, @refl]), {:order, :bot})

    cut(
      0,
      truth(),
      {:meet, arrow, p},
      both(h, k),
      trans(arrow, proj_left(arrow, p, hyp(0)), [{:order, :casesOf}, bad, @refl])
    )
  end

  def specialize(i, a, p, x, h, s, m) do
    all = inter(i, a, p)
    trans(all, proj_right(truth(), all, h), [{:bind, {:interL, x}}, s, m, @refl])
  end

  defp collect_r(x, s, h), do: witness(x, s, {:order, :top}, select_r(h))

  @doc "A symbolic equation with every intermediate carried in the certificate."
  def calculate(x, y, steps, inputs) when steps > 0 do
    {args, proofs} = Enum.unzip(inputs)
    via = Stream.iterate(x, &Calculation.next/1) |> Stream.drop(1) |> Enum.take(steps - 1)
    [{:calculate, {:reduce, x, y, via, args}}, proofs]
  end

  def calculated_singleton(p, x, h), do: [{:calculate, {:singleton, p, x}}, h]

  @doc "The four recursion equations of the structural programs for + and ×."
  def arithmetic(op, :zero) do
    p = Higher.primitive(op)
    x = {:run, p, {:pair, nil, @x}}
    y = if op == :plus, do: @x, else: nil
    operation = if op == :plus, do: &Higher.plus/2, else: &Higher.times/2

    claim =
      Higher.forall(:num, fn n ->
        result = if op == :plus, do: n, else: Higher.num(0)
        Higher.equal(operation.(Higher.num(0), n), result)
      end)

    steps = universal(calculate(x, y, 2, [{@x, hyp(0)}]))
    proof(0, truth(), Higher.statement(claim), steps)
  end

  def arithmetic(op, :succ) do
    p = Higher.primitive(op)
    x = {:run, p, {:pair, {:pair, nil, @x}, @z}}
    rest = {:run, p, {:pair, @x, @z}}

    y =
      case op do
        :plus -> {:pair, nil, rest}
        :times -> {:run, Higher.primitive(:plus), {:pair, @z, rest}}
      end

    operation = if op == :plus, do: &Higher.plus/2, else: &Higher.times/2

    claim =
      Higher.forall(:num, fn m ->
        Higher.forall(:num, fn n ->
          term = operation.(m, n)
          result = if op == :plus, do: Higher.succ(term), else: Higher.plus(n, term)
          Higher.equal(operation.(Higher.succ(m), n), result)
        end)
      end)

    count = if op == :plus, do: 7, else: 8
    steps = universal(universal(calculate(x, y, count, [{@z, hyp(2)}, {@x, hyp(0)}])))
    proof(0, truth(), Higher.statement(claim), steps)
  end

  @doc "Arithmetic induction for every mathematical predicate, as an inclusion proof."
  def higher_induction do
    numbers = Higher.carrier(:num)
    succ = {:prod, truth(), @x}
    px = inc(0, app(0, 0, @z, @x), truth())
    ps = inc(0, app(0, 0, @z, succ), truth())
    base = inc(0, app(0, 0, @x, truth()), truth())
    step = every(0, numbers, imp(px, ps))
    inv = collect(0, px)

    number = proj_left(numbers, up(inv), hyp(1))
    inside = proj_right(numbers, up(inv), hyp(1))
    ih = extract(0, under(px), @x, hyp(0), inside)
    call = specialize(0, numbers, imp(under(px), under(ps)), @x, hyp(2), hyp(0), number)
    singleton = [{:bridge, {:paired, 0, truth(), @x}}, @one, hyp(0)]
    next = collect_r(succ, singleton, mp(px, ps, call, ih))
    start = collect_r(truth(), @one, hyp(1))

    closed =
      induction(0, Higher.nat_layer(), inv, [{:order, :casesOf}, start, {:bind, :unionL}, next])

    use = universal(extract(0, under(px), @x, hyp(0), trans(numbers, hyp(1), hyp(2))))
    steps = universal(introduce(base, introduce(step, cut(0, numbers, inv, closed, use))))
    proof(0, truth(), Higher.statement(Higher.induction_law()), steps)
  end

  @doc "Substitute equals in an arbitrary predicate on a specified finite sort."
  def leibniz(sort) do
    i = Higher.level(sort)
    x = {:var, 2}
    y = @z
    p = @x
    px = inc(0, app(i, 0, p, x), truth())
    test = inc(0, app(i, 0, up(p), @x), truth())
    xy = inc(i, x, y)
    yx = inc(i, y, x)
    l = read(i, x, y, proj_left(xy, yx, hyp(1)))
    r = read(i, y, x, proj_right(xy, yx, hyp(1)))
    step = trans(px, hyp(0), [{:order, {:replace, i, test, x, y}}, l, r])
    steps = universal(universal(universal(introduce(eqv(i, x, y), introduce(px, step)))))
    proof(0, truth(), Higher.statement(Higher.leibniz(sort)), steps)
  end

  def higher_beta(sort) do
    i = Higher.level(sort)
    a = Higher.carrier(sort)

    law =
      Higher.forall(sort, fn x ->
        Higher.equal(Higher.app(Higher.lam(sort, fn y -> y end), x), x)
      end)

    steps = universal(beta(i, i, a, @x, @x, typed_proof(i, @x, a, hyp(0), hyp(1))))
    proof(0, truth(), Higher.statement(law), steps)
  end

  def higher_eta(source, target) do
    sort = Higher.arrow(source, target)
    i = Higher.level(source)
    j = Higher.level(target)
    a = Higher.carrier(source)
    b = Higher.carrier(target)

    law =
      Higher.forall(sort, fn f ->
        Higher.equal(Higher.lam(source, fn x -> Higher.app(f, x) end), f)
      end)

    hf = typed_proof(Higher.level(sort), @x, Higher.carrier(sort), hyp(0), hyp(1))
    steps = universal(eta(i, j, a, up(b), @x, hf))
    proof(0, truth(), Higher.statement(law), steps)
  end

  def powersets(i) do
    a = universe(i)
    b = power(i, decode_set(i, @x))

    steps =
      lambda_in(i + 1, i + 2, a, universe(i + 1), box(b), {:bridge, {:boxed, i + 1, b}}, [
        {:bind, {:exR, b}},
        @refl
      ])

    proof(
      i + 3,
      lambda(i + 1, i + 2, a, box(b)),
      mixed_pi(i + 1, i + 2, a, universe(i + 1)),
      steps
    )
  end
end
