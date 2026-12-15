defmodule ProofSTT.Foundation.Cycle do
  @moduledoc """
  Check a nonempty cycle of required subcomputations. An unsuccessful
  prefix directs the walk into that prefix and never closes a proof.
  """
  alias ProofSTT.Machine

  def valid?(cmd, fuel, start, period) when period > 0 do
    case walk(cmd, fuel, start) do
      nil -> false
      c -> walk(c, fuel, period) == c
    end
  end

  def valid?(_, _, _, _), do: false

  defp walk(nil, _, _), do: nil
  defp walk(c, _, 0), do: c
  defp walk(c, n, k), do: walk(needed(c, n), n, k - 1)

  defp follow(c, n, k) do
    case Machine.run(n, c) do
      {:ok, v} -> k.(v)
      _ -> c
    end
  end

  defp needed({:eval, s, {:cons, a, b}}, n),
    do: follow({:eval, s, a}, n, fn _ -> {:eval, s, b} end)

  defp needed({:eval, s, {:app, f, x}}, n) do
    follow({:eval, s, f}, n, fn g ->
      follow({:eval, s, x}, n, fn v -> {:call, g, v} end)
    end)
  end

  defp needed({:eval, s, {:ifNil, t, a, b}}, n),
    do: follow({:eval, s, t}, n, fn x -> {:eval, s, if(x == nil, do: a, else: b)} end)

  defp needed({:eval, s, {:recList, z, _}}, _), do: {:eval, s, z}
  defp needed({:call, {:closure, b, s}, x}, _), do: {:eval, [x | s], b}

  defp needed({:call, {:recList, _, b, s} = f, {:cons, h, t}}, n),
    do: follow({:call, f, t}, n, fn v -> {:eval, [v, h, t | s], b} end)

  defp needed(_, _), do: nil
end
