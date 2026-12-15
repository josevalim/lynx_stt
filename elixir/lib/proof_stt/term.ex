defmodule ProofSTT.Term do
  @moduledoc """
  Construct explicit dependent programs and equality proofs. Elaboration
  produces a machine expression, a type, and portable evidence for both.
  The argument to a value binder names the value in programs and its
  singleton in types. A type binder has no runtime position.
  """
  alias ProofSTT.{Algebra, Dependent, Search}
  alias ProofSTT.Derive, as: D

  def lam(domain, body), do: {:lam, domain, body}
  def app(f, arg), do: {:app, f, arg}
  def poly(body), do: {:poly, body}
  def specialize(term, arg), do: {:specialize, term, arg}
  def pack(domain, family, x, y), do: {:pack, domain, family, x, y}
  def first(pair), do: {:fst, pair}
  def second(pair), do: {:snd, pair}
  def eliminate(pair, motive, f), do: {:elim, pair, motive, f}
  def exact_name(term), do: {:precise, term}
  def as(term, type), do: {:cast, term, type}
  def refl(type), do: {:refl, type}
  def symm(proof), do: {:symm, proof}
  def trans(p, q), do: {:trans, p, q}
  def congr(motive, p), do: {:congr, motive, p}
  def transport(motive, p, v), do: {:transport, motive, p, v}
  def j(motive, p, v), do: {:j, motive, p, v}
  def beta(lambda, arg), do: {:beta, lambda, arg}
  def first_beta(x, y), do: {:proj_beta, :fst, x, y}
  def second_beta(x, y), do: {:proj_beta, :snd, x, y}
  def pair_eta(p), do: {:eta, p}

  @doc "Return {:ok, machine_expression, expanded_type, json} or an error."
  def certify(term) do
    {t, d} = infer(term, [])
    {x, a, _} = D.le(d)
    unless x == Dependent.out([], t), do: throw(:name_mismatch)
    {lhs, rhs, code} = d
    unless rhs == Dependent.typed(x, a), do: throw(:type_mismatch)

    with {:ok, json} <- Search.finish_shared(lhs, rhs, List.flatten([code])) do
      {:ok, Dependent.erase(t), a, json}
    end
  catch
    reason when is_atom(reason) -> {:error, reason}
  end

  defp type(t, s), do: ProofSTT.elaborate(t, Enum.map(s, &elem(&1, 0)))

  defp enter(s, a) do
    id = make_ref()

    vars =
      Enum.map(s, fn
        {i, :type} -> {i, :type}
        {i, t} -> {i, Algebra.up(t)}
      end)

    {{:bound, id}, [{id, if(a == :type, do: a, else: Algebra.up(a))} | vars]}
  end

  defp family(f, s) when is_function(f, 1) do
    {x, scope} = enter(s, :type)
    type(f.(x), scope)
  end

  defp entries(s) do
    for {{id, t}, i} <- Enum.with_index(s), t != :type, do: {id, {:var, i}, t}
  end

  defp env(s), do: Enum.map(entries(s), &elem(&1, 1))

  defp names(s) do
    Enum.reduce(Enum.reverse(Enum.with_index(entries(s))), D.refl(Algebra.top()), fn {{_, x, a},
                                                                                      i},
                                                                                     rest ->
      D.both(D.left(D.hyp(i, Dependent.typed(x, a))), rest)
    end)
  end

  defp coerce(d, b) do
    {_, a, _} = D.le(d)
    if a == b, do: d, else: D.cast(d, D.auto(a, b))
  end

  # Recover the binder only when its whole expansion agrees.
  defp domain({:meet, _, {:arr, {:meet, _, {:neg, lifted}}, :bot}}),
    do: Algebra.inst(lifted, :bot)

  defp domain(_), do: throw(:expected_binder)

  defp function({:all, {:join, {:neg, bound}, {:arr, {:var, 0}, b}}} = t) do
    a = domain(bound)
    unless t == Algebra.pi(a, b), do: throw(:expected_pi)
    {a, b}
  end

  defp function(_), do: throw(:expected_pi)

  defp pair({:neg, {:all, {:neg, {:meet, bound, {:prod, {:var, 0}, {:prod, b, nil}}}}}} = t) do
    a = domain(bound)
    unless t == Dependent.sum(a, b), do: throw(:expected_pair)
    {a, b}
  end

  defp pair(_), do: throw(:expected_pair)

  defp endpoints({:meet, nil, {:meet, {:arr, {:meet, x, {:neg, y}}, :bot}, _}} = t) do
    unless t == Dependent.ident(x, y), do: throw(:expected_identity)
    {x, y}
  end

  defp endpoints(_), do: throw(:expected_identity)

  defp abstract(d, s, t, a, inner),
    do: D.abstract(d, env(s), t, a, names(s), names(inner))

  defp infer({:bound, id}, s) do
    case Enum.find(Enum.with_index(entries(s)), fn {{i, _, _}, _} -> id == i end) do
      nil -> throw(:unbound_term)
      {{_, x, a}, i} -> {{:var, i}, D.hyp(i, Dependent.typed(x, a))}
    end
  end

  defp infer(nil, _), do: {nil, D.constant(nil)}
  defp infer({:atom, x} = t, _) when is_binary(x), do: {t, D.constant(t)}

  defp infer({:cast, e, target}, s) do
    {t, d} = infer(e, s)
    {t, coerce(d, type(target, s))}
  end

  defp infer({:precise, e}, s) do
    {t, d} = infer(e, s)
    {t, D.precise(d)}
  end

  defp infer({:lam, domain, body}, s) do
    a = type(domain, s)
    {x, scope} = enter(s, a)
    {t, d} = infer(body.(x), scope)
    {{:lam, t}, abstract(d, s, t, a, scope)}
  end

  defp infer({:app, f, arg}, s) do
    {t, d} = infer(f, s)
    {_, ty, _} = D.le(d)
    {a, _} = function(ty)
    {u, k} = infer(arg, s)
    {{:app, t, u}, D.invoke(d, coerce(k, a))}
  end

  defp infer({:poly, body}, s) do
    {x, scope} = enter(s, :type)
    {t, d} = infer(body.(x), scope)
    {t, D.quantify(d, Dependent.out(env(s), t))}
  end

  defp infer({:specialize, f, a}, s) do
    {t, d} = infer(f, s)
    unless match?({_, {:all, _}, _}, D.le(d)), do: throw(:expected_polymorphic)
    {t, D.instantiate(d, type(a, s))}
  end

  defp infer({:pack, domain, f, l, r}, s) do
    a = type(domain, s)
    b = family(f, s)
    {t, d} = infer(l, s)
    {u, k} = infer(r, s)
    {x, _, _} = D.le(d)
    {{:pair, t, u}, D.pack_pair(coerce(d, a), coerce(k, Algebra.inst(b, x)), b)}
  end

  defp infer({op, pair}, s) when op in [:fst, :snd, :eta] do
    {t, d} = infer(pair, s)
    {_, ty, _} = D.le(d)
    {a, b} = pair(ty)
    h = D.unpack(d, a, b)

    case op do
      :fst -> {{:fst, t}, D.left(h)}
      :snd -> {{:snd, t}, D.left(D.right(h))}
      :eta -> {nil, D.equal(D.right(D.right(h)))}
    end
  end

  defp infer({:elim, pair, motive, f}, s) do
    {t, d} = infer(pair, s)
    {_, ty, _} = D.le(d)
    {a, b} = pair(ty)
    m = family(motive, s)
    {u, k} = infer(f, s)
    payload = Algebra.inst(Algebra.under(Algebra.under(m)), Dependent.tuple({:var, 1}, {:var, 0}))
    g = coerce(k, Algebra.pi(a, Algebra.pi(b, payload)))

    proof =
      D.cut(D.both(d, g), fn h ->
        unpacked = D.unpack(D.left(h), a, b)
        partially = D.invoke(D.right(h), D.left(unpacked))
        result = D.invoke(partially, D.left(D.right(unpacked)))
        D.cast(result, D.replace(m, D.symmetry(D.right(D.right(unpacked)))))
      end)

    {{:app, {:app, u, {:fst, t}}, {:snd, t}}, proof}
  end

  defp infer({:refl, a}, s), do: {nil, D.equal_refl(type(a, s))}

  defp infer({:symm, p}, s) do
    {_, _, h} = equality(p, s)
    {nil, D.equal(D.symmetry(h))}
  end

  defp infer({:trans, p, q}, s) do
    {{_, x}, _, h} = equality(p, s)
    {{y, _}, _, k} = equality(q, s)
    unless x == y, do: throw(:different_endpoints)
    {nil, D.equal(D.chain(h, k))}
  end

  defp infer({:congr, motive, p}, s) do
    {_, _, h} = equality(p, s)
    {nil, D.equal(D.congr(family(motive, s), h))}
  end

  defp infer({:transport, motive, p, v}, s) do
    {{a, _}, _, h} = equality(p, s)
    {t, d} = infer(v, s)
    m = family(motive, s)
    {t, D.cast(coerce(d, Algebra.inst(m, a)), D.replace(m, h))}
  end

  defp infer({:j, motive, p, v}, s) do
    {{a, b}, e, h} = equality(p, s)
    {t, d} = infer(v, s)
    {y, outer} = enter(s, :type)
    {w, inner} = enter(outer, :type)
    m = type(motive.(y, w), inner)
    at_nil = Algebra.inst(m, nil)
    at_b = Algebra.under_inst(m, b)
    k = D.trans(D.replace(at_nil, h), D.replace(at_b, D.symmetry(D.proof_eq(e))))
    {t, D.cast(coerce(d, Algebra.inst(at_nil, a)), k)}
  end

  defp infer({:beta, {:lam, domain, body}, arg}, s) do
    a = type(domain, s)
    {x, scope} = enter(s, a)
    {t, d} = infer(body.(x), scope)
    {_, k} = infer(arg, s)
    abs = abstract(D.precise(d), s, t, a, scope)
    {nil, D.beta(d, coerce(k, a), abs, a)}
  end

  defp infer({:proj_beta, op, l, r}, s) when op in [:fst, :snd] do
    {_, d} = infer(l, s)
    {_, k} = infer(r, s)
    {x, _, _} = D.le(d)
    {y, _, _} = D.le(k)
    b = Algebra.up(y)
    h = D.unpack(D.pack_pair(D.precise(d), D.precise(k), b), x, b)

    proof =
      case op do
        :fst -> D.singleton_eq(D.left(h), D.left(d))
        :snd -> D.singleton_eq(D.left(D.right(h)), D.left(k))
      end

    {nil, D.equal(proof)}
  end

  defp infer(_, _), do: throw(:unknown_term)

  defp equality(p, s) do
    {_, d} = infer(p, s)
    {_, ty, _} = D.le(d)
    {endpoints(ty), d, D.read_eq(d)}
  end
end
