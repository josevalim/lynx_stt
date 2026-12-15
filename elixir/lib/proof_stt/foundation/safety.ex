defmodule ProofSTT.Foundation.Safety do
  @moduledoc """
  Partial-correctness annotations. The recursive call generates two
  explicit inclusions for the closure identity and the input type.
  The recursive contract is never available as a local hypothesis.
  """
  alias ProofSTT.Foundation.Plan
  import ProofSTT.Foundation.Types

  def erase({:proven, p}), do: Plan.erase(p)
  def erase({:cons, x, y}), do: {:cons, erase(x), erase(y)}
  def erase({:app, f, x, _}), do: {:app, erase(f), erase(x)}
  def erase({:again, f, x}), do: {:app, erase(f), erase(x)}
  def erase({:ifNil, t, y, n}), do: {:ifNil, erase(t), erase(y), erase(n)}
  def erase({:ascribe, p, _}), do: erase(p)

  def goals(p, g, a, b, env) do
    ctx = extend(g, a)
    ts = [{:var, 0} | Enum.map(env, &{:lit, &1})]
    spec = {lam(erase(p), env), up(a), up(b), ts}
    {t, gs} = infer(p, ctx, spec)
    [{ctx, t, up(b)} | gs]
  end

  defp infer({:proven, p}, g, {_, _, _, ts}), do: Plan.infer(p, g, ts)

  defp infer({:cons, x, y}, g, spec) do
    {a, p} = infer(x, g, spec)
    {b, q} = infer(y, g, spec)
    {{:prod, a, b}, p ++ q}
  end

  defp infer({:app, f, x, b}, g, spec) do
    {c, p} = infer(f, g, spec)
    {a, q} = infer(x, g, spec)
    {b, [{g, c, {:arr, a, b}} | p ++ q]}
  end

  defp infer({:again, f, x}, g, {self, input, output, _} = spec) do
    {c, p} = infer(f, g, spec)
    {a, q} = infer(x, g, spec)
    {output, [{g, c, self}, {g, a, input} | p ++ q]}
  end

  defp infer({:ifNil, t, y, n}, g, spec) do
    {a, p} = infer(t, g, spec)
    {b, q} = infer(y, [{a, truth()} | g], spec)
    {c, r} = infer(n, [{a, {:neg, truth()}} | g], spec)
    {{:join, b, c}, [{g, truth(), single(a)} | p ++ q ++ r]}
  end

  defp infer({:ascribe, t, a}, g, spec) do
    {b, p} = infer(t, g, spec)
    {a, [{g, b, a} | p]}
  end
end
