defmodule ProofSTT.Foundation.Pointwise do
  @moduledoc """
  Derive the relational type of the executable list map. The two
  universal parameters are an element type and a type of pairs.
  The latter can specify different output types for different inputs.
  """
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive
  alias ProofSTT.Foundation.{Plan, Higher, Recursor, Ranked}
  @x {:var, 0}
  @y {:var, 1}
  @z {:var, 2}
  @w {:var, 3}
  @top {:order, :top}

  defp layer(r) do
    row = {:prod, {:prod, @w, @y}, {:prod, @z, @x}}
    tails = {:iUnion, top(), {:iUnion, fiber(@w, @x), row}}
    heads = {:iUnion, top(), {:iUnion, fiber({:var, r + 2}, @x), tails}}
    {:join, {:prod, truth(), truth()}, heads}
  end

  defp mapped(r, xs), do: fiber(mu(layer(r)), xs)

  def plan do
    step = {:cons, {:app, @w, @y, fiber(@w, @x)}, @x}
    {:recList, @z, mapped(2, @x), nil, step}
  end

  defp row(r, xs, ys, single, branch) do
    t = layer(r)
    g = mu(t)
    member = trans(inst(t, g), branch, fold(t))
    guard = reflect({:prod, xs, ys}, g, member)
    union(ys, single, @top, union(truth(), literal(nil), guard, refl()))
  end

  defp step do
    last = union(@x, hyp(0), hyp(1), refl())
    tails = union(@w, hyp(6), @top, last)
    heads = union(@z, hyp(4), @top, union(@y, hyp(2), hyp(3), tails))
    pair = [{:order, {:paired, @y, @x}}, hyp(2), hyp(0)]
    [{:bind, :unpack}, row(5, {:prod, @z, @w}, {:prod, @y, @x}, pair, inr(heads))]
  end

  defp call do
    i = {:var, 4}
    family = fiber(i, @x)
    proj = trans(pi(i, family), hyp(5), right(refl()))
    trans(inter(i, total(@x, family)), proj, [{:bind, {:interL, @x}}, hyp(0), hyp(1), refl()])
  end

  def derive do
    f = pi(@y, fiber(@y, @x))
    base = row(1, truth(), truth(), literal(nil), inl(refl()))
    {[], {a, b, p}} = program(f, plan(), [], [base, step(), call()])
    bundle(a, {:all, {:all, b}}, [{:bind, :allR}, {:bind, :allR}, p])
  end

  @doc "The closed ranked claim that map preserves every vector length."
  def lengths do
    a = Recursor.vec(0, @z, @x)
    b = Recursor.vec(0, @y, @x)
    spec = Ranked.total(Ranked.total(@z, @y), Ranked.total(a, b))
    p = Ranked.inc(0, lam(Plan.erase(plan())), spec)
    Ranked.every_type(0, Ranked.every_type(0, Ranked.every(0, Higher.carrier(:num), p)))
  end
end
