defmodule ProofSTT.Foundation.Behavior do
  @moduledoc """
  Construct a finite proof of equivalence under arbitrary use. Each
  successful call to either closure returns the calling closure.
  The candidate relation needs just one ordered pair per direction.
  """
  import ProofSTT.Foundation.Types
  import ProofSTT.Foundation.Derive

  @x {:var, 0}
  @body {:app, {:var, 1}, {:var, 1}}
  defp maker(env), do: {:closure, {:lam, @body}, env}
  def spin(env), do: {:closure, @body, [maker(env) | env]}

  defp produces(env, a) do
    f = maker(env)
    v = {:lit, spin(env)}
    plan = {:app, {:var, 1}, {:var, 1}, v}
    observed = {:call, {:observe, 2, f, f, {:ok, spin(env)}}}

    [
      {:call, {:program, a, plan}},
      pi_total(a, v),
      read({:lit, f}, total({:lit, f}, v), observed)
    ]
  end

  def productive(env) do
    t = total(truth(), @x)
    v = {:lit, spin(env)}
    bundle(v, nu(t), coinduct(t, v, produces(env, truth())))
  end

  defp non_nil(f) do
    t = {:lit, f}
    bad = contradict(truth(), read(t, truth(), hyp(0)), {:order, :apart})
    implication(inc(t, truth()), [{:order, {:empty, t}}, literal(f), bad])
  end

  defp projection_fails(f, i),
    do: {:call, {:observe, 1, {:recList, nil, {:var, i}, []}, f, :error}}

  defp output(env) do
    f = spin(env)
    t = {:lit, f}
    out = image(t, @x)
    p = [{:call, {:result, t, @x, t}}, literal(f), hyp(0), produces(env, @x)]
    h = typed(out, t)
    {out, trans(h, p, left(refl())), read(out, t, trans(h, p, right(refl())))}
  end

  defp successes(env1, env2) do
    {x, sx, px} = output(env1)
    {y, sy, py} = output(env2)
    single = [{:order, {:paired, x, y}}, sx, sy]
    related = both(refl(), [{:order, :prod}, px, py])
    inr(inr(union({:prod, x, y}, single, related, refl())))
  end

  defp direction(env1, env2) do
    f = spin(env1)
    g = spin(env2)
    pair = {:prod, {:lit, f}, {:lit, g}}
    shape = both(non_nil(f), non_nil(g))
    parts = inr(both(inl(projection_fails(g, 1)), inl(projection_fails(g, 2))))
    calls = both(refl(), [{:bind, :interR}, successes(env1, env2)])
    guard = union(truth(), literal(nil), both(shape, both(parts, calls)), refl())
    at_g = union({:lit, g}, literal(g), {:order, :top}, guard)
    at_f = union({:lit, f}, literal(f), {:order, :top}, at_g)
    [{:call, :context}, literal(f), literal(g), coinduct(simulation_body(), pair, at_f)]
  end

  def compare(env1, env2) do
    x = {:lit, spin(env1)}
    y = {:lit, spin(env2)}
    l = {:arr, x, :bot}
    r = {:arr, y, :bot}
    p = reflect(l, r, direction(env2, env1))
    q = reflect(r, l, direction(env1, env2))
    bundle(truth(), contextual(x, y), both(q, p))
  end
end
