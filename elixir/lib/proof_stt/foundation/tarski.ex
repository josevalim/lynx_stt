defmodule ProofSTT.Foundation.Tarski do
  @moduledoc """
  Dependent terms and codes for the finite universes. A binder calls its
  builder once with a fresh name. The result is a finite syntax tree.
  Variables name values, including type codes. Use el/1 to read a code
  as a type and code/1 to form a code from a type.

  infer/1 returns the rank, the singleton term and its type, in the
  ranked algebra. certificate/1 additionally checks the full proof
  stream. forall/2 closes a declaration without building a graph.
  """

  alias ProofSTT.Foundation.Levels
  alias ProofSTT.Wire
  alias ProofSTT.Foundation.Ranked, as: R
  alias ProofSTT.Foundation.LevelProof, as: P

  @refl {:order, :refl}
  @one {:bridge, {:literal, nil}}
  @binary [:join, :meet, :prod, :arr, :eq]

  def universe(i), do: {:univ, i}
  def bot(i), do: {:bot, i}
  def top(i), do: neg(bot(i))
  def point(t), do: {:point, t}
  def el(t), do: {:el, t}
  def power(a), do: {:power, a}
  def promote(a, n), do: {:promote, a, n}
  def neg(a), do: {:neg, a}
  def join(a, b), do: {:join, a, b}
  def meet(a, b), do: {:meet, a, b}
  def product(a, b), do: {:prod, a, b}
  def arrow(a, b), do: {:arr, a, b}
  def equal(a, b), do: {:eq, a, b}
  def pi(a, b), do: binder(:pi, a, b)
  def sigma(a, b), do: binder(:sigma, a, b)
  def union(a, b), do: binder(:union, a, b)

  def literal(v), do: {:lit, v}
  def code(a), do: {:code, a}
  def lam(a, b), do: binder(:lam, a, b)
  def forall(a, b), do: binder(:forall, a, b)
  def app(f, x), do: {:app, f, x}
  def pair(x, family, y), do: {:pair, binder(:components, x, family), y}
  def first(p), do: {:fst, p}
  def second(p), do: {:snd, p}
  def lift(x, n), do: {:lift, x, n}
  def refl(a), do: {:refl, a}
  def decode(a), do: {:decode, a}
  def symm(e), do: {:symm, e}
  def convert(x, e), do: {:convert, x, e}
  def beta(f, x), do: {:beta, f, x}
  def eta(f), do: {:eta, f}
  def pack(x), do: {:pack, x}

  defp binder(k, a, body) when is_function(body, 1) do
    id = make_ref()
    {k, a, id, body.({:name, id})}
  end

  defp subst({:name, id}, id, x), do: x
  defp subst({:lit, _} = t, _, _), do: t

  defp subst(t, id, x) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.map(&subst(&1, id, x)) |> List.to_tuple()

  defp subst(t, _, _), do: t

  defp lookup(env, id) do
    case Enum.find_index(env, fn {r, _, _} -> r == id end) do
      nil -> raise ArgumentError, "a bound variable escaped its scope"
      n -> {n, Enum.at(env, n)}
    end
  end

  defp sort({:univ, i}, _) when is_integer(i) and i >= 0, do: {i + 1, R.universe(i)}
  defp sort({:bot, i}, _) when is_integer(i) and i >= 0, do: {i, :bot}
  defp sort({:lit, _} = t, _), do: {0, t}

  defp sort({:point, t}, env) do
    {i, x, _, _} = term(t, env)
    {i, x}
  end

  defp sort({:el, c}, env) do
    case term(c, env) do
      {_, x, {:univ, i}, _} -> {i, R.decode_set(i, x)}
      _ -> raise ArgumentError, "decoding requires a term in a universe"
    end
  end

  defp sort({:power, a}, env) do
    {i, t} = sort(a, env)
    {i + 1, R.power(i, t)}
  end

  defp sort({:promote, a, n}, env) when is_integer(n) and n >= 0 do
    {i, t} = sort(a, env)
    {i + n, R.promote(i, i + n, t)}
  end

  defp sort({:neg, a}, env) do
    {i, t} = sort(a, env)
    {i, {:neg, t}}
  end

  defp sort({op, a, b}, env) when op in @binary do
    {i, t} = sort(a, env)
    {j, u} = sort(b, env)
    if i != j, do: raise(ArgumentError, "types at different ranks")

    case op do
      :arr when i != 0 -> raise ArgumentError, "executable arrows have rank zero"
      :eq -> {0, R.eqv(i, t, u)}
      _ -> {i, {op, t, u}}
    end
  end

  defp sort({op, a, id, b}, env) when op in [:pi, :sigma, :union] do
    {i, t} = sort(a, env)
    {j, u} = sort(b, [{id, i, a} | env])

    case op do
      :pi -> {max(i, j) + 1, R.mixed_pi(i, j, t, u)}
      :sigma -> {max(i, j), R.mixed_sum(i, j, t, u)}
      :union -> {j, {:iUnion, i, t, u}}
    end
  end

  defp sort(_, _), do: raise(ArgumentError, "expected a type")

  defp checked(t, a, env) do
    {i, x, b, h} = term(t, env)

    if sort(a, env) != sort(b, env),
      do: raise(ArgumentError, "type mismatch, provide an explicit conversion")

    {i, x, h}
  end

  defp projection(q, h, side), do: P.trans(q, h, [{:order, side}, @refl])
  defp single(i, x, t, h), do: projection(R.typed(i, x, t), h, :left)
  defp member(i, x, t, h), do: P.read(i, x, t, projection(R.typed(i, x, t), h, :right))

  defp equality(a, b, env, l, r) do
    {i, t} = sort(a, env)
    {^i, u} = sort(b, env)
    assert_eq(a, b, i, t, u, P.both(P.reflect(i, t, u, l), P.reflect(i, u, t, r)))
  end

  defp assert_eq(a, b, i, t, u, h) do
    p = R.eqv(i, t, u)
    {0, R.truth(), equal(a, b), P.typed_proof(0, R.truth(), p, @one, h)}
  end

  defp equation(e, env) do
    case term(e, env) do
      {0, {:lit, nil}, {:eq, a, b}, h} ->
        {i, t} = sort(a, env)
        {^i, u} = sort(b, env)
        {a, b, i, t, u, member(0, R.truth(), R.eqv(i, t, u), h)}

      _ ->
        raise ArgumentError, "expected an explicit equality proof"
    end
  end

  defp term({:name, id}, env) do
    {n, {_, i, a}} = lookup(env, id)
    {^i, t} = sort(a, env)
    x = {:var, n}
    {i, x, a, P.typed_proof(i, x, t, P.hyp(n * 2), P.hyp(n * 2 + 1))}
  end

  defp term({:lit, v} = x, _) do
    {0, x, x, P.typed_proof(0, x, x, {:bridge, {:literal, v}}, @refl)}
  end

  defp term({:code, a}, env) do
    {i, t} = sort(a, env)
    s = {:bridge, {:boxed, i, t}}
    m = [{:bind, {:exR, t}}, @refl]
    {i + 1, R.box(t), universe(i), P.typed_proof(i + 1, R.box(t), R.universe(i), s, m)}
  end

  defp term({:lam, a, id, body}, env) do
    {i, t} = sort(a, env)
    f = [{id, i, a} | env]
    {j, x, b, h} = term(body, f)
    {^j, u} = sort(b, f)
    steps = P.lambda_typed(i, j, t, u, x, single(j, x, u, h), member(j, x, u, h))
    {max(i, j) + 1, R.lambda(i, j, t, x), {:pi, a, id, b}, steps}
  end

  defp term({:app, f, x}, env) do
    {g, a, id, b, i, j, t, u, h} = function(f, env)
    {^i, y, k} = checked(x, a, env)
    {j, R.app(i, j, g, y), subst(b, id, x), P.application(i, j, t, u, g, y, h, k)}
  end

  defp term({:pair, {:components, x, id, b}, y}, env) do
    {i, r, a, h} = term(x, env)
    {^i, t} = sort(a, env)
    {j, u} = sort(b, [{id, i, a} | env])
    {^j, s, k} = checked(y, subst(b, id, x), env)
    {max(i, j), R.pack(i, j, r, s), {:sigma, a, id, b}, P.pair_in(i, j, t, u, r, s, h, k)}
  end

  defp term({op, p}, env) when op in [:fst, :snd] do
    case term(p, env) do
      {_, r, {:sigma, a, id, b}, h} ->
        {i, t} = sort(a, env)
        {j, u} = sort(b, [{id, i, a} | env])
        x = R.first(i, j, r)
        y = R.second(i, j, r)
        q = {:meet, R.typed(i, x, t), R.typed(j, y, R.inst(u, x))}
        k = P.pair_out(i, j, t, u, r, h)

        case op do
          :fst -> {i, x, a, projection(q, k, :left)}
          :snd -> {j, y, subst(b, id, first(p)), projection(q, k, :right)}
        end

      _ ->
        raise ArgumentError, "projection requires a dependent pair"
    end
  end

  defp term({:pack, x}, env) do
    {_, _, a, _} = term(x, env)
    term(pair(code(a), &el/1, convert(x, symm(decode(a)))), env)
  end

  defp term({:lift, x, n}, env) when is_integer(n) and n >= 0 do
    {i, r, a, h} = term(x, env)
    {^i, t} = sort(a, env)

    {j, s, _, k} =
      Enum.reduce(1..n//1, {i, r, t, h}, fn _, {j, v, b, k} ->
        lifted = R.lift_set(j, b)
        y = R.box(v)
        m = P.witness(v, single(j, v, b, k), member(j, v, b, k), @refl)
        {j + 1, y, lifted, P.typed_proof(j + 1, y, lifted, {:bridge, {:boxed, j, v}}, m)}
      end)

    {j, s, promote(a, n), k}
  end

  defp term({:decode, a}, env) do
    {i, t} = sort(a, env)
    equality(el(code(a)), a, env, P.decode_l(i, t), P.decode_r(i, t))
  end

  defp term({:refl, a}, env), do: equality(a, a, env, @refl, @refl)

  defp term({:symm, e}, env) do
    {a, b, i, t, u, h} = equation(e, env)
    q = R.eqv(i, t, u)
    assert_eq(b, a, i, u, t, P.both(projection(q, h, :right), projection(q, h, :left)))
  end

  defp term({:convert, x, e}, env) do
    {a, b, i, t, u, h} = equation(e, env)
    {^i, y, k} = checked(x, a, env)
    le = P.read(i, t, u, projection(R.eqv(i, t, u), h, :left))
    m = P.trans(t, member(i, y, t, k), le)
    {i, y, b, P.typed_proof(i, y, u, single(i, y, t, k), m)}
  end

  defp term({:beta, {:lam, a, id, body} = f, x}, env) do
    {_, _, _, _, i, j, t, _, _} = function(f, env)
    {^i, r, h} = checked(x, a, env)
    {^j, d, _, _} = term(body, [{id, i, a} | env])
    z = R.app(i, j, R.lambda(i, j, t, d), r)

    assert_eq(
      point(app(f, x)),
      point(subst(body, id, x)),
      j,
      z,
      R.inst(d, r),
      P.beta(i, j, t, d, r, h)
    )
  end

  defp term({:eta, f}, env) do
    {g, a, _, _, i, j, t, u, h} = function(f, env)
    l = R.lambda(i, j, t, R.app(i, j, R.up(g), {:var, 0}))
    assert_eq(point(lam(a, &app(f, &1))), point(f), max(i, j) + 1, l, g, P.eta(i, j, t, u, g, h))
  end

  defp term(_, _), do: raise(ArgumentError, "expected a dependent term")

  defp function(f, env) do
    case term(f, env) do
      {_, g, {:pi, a, id, b}, h} ->
        {i, t} = sort(a, env)
        {j, u} = sort(b, [{id, i, a} | env])
        {g, a, id, b, i, j, t, u, h}

      _ ->
        raise ArgumentError, "application or eta requires a function"
    end
  end

  defp close({:forall, a, id, b}, env) do
    {i, t} = sort(a, env)
    {p, h} = close(b, [{id, i, a} | env])
    {R.every(i, t, p), P.universal(h)}
  end

  defp close(expr, env) do
    {i, x, a, h} = term(expr, env)
    {^i, t} = sort(a, env)
    {R.typed(i, x, t), h}
  end

  def expand(a), do: sort(a, [])

  def infer(expr) do
    {i, x, a, _} = term(expr, [])
    {^i, t} = sort(a, [])
    {i, x, t}
  end

  def certificate(expr) do
    {p, h} = close(expr, [])
    cert = P.proof(0, R.truth(), p, h)
    if !Levels.valid?(cert), do: raise(ArgumentError, "dependent proof failed replay")
    cert
  end

  def export(expr) do
    json = Wire.encode_levels_shared(certificate(expr))
    :accepted = Levels.check(json)
    json
  end
end
