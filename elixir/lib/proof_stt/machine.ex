defmodule ProofSTT.Machine do
  @moduledoc """
  The strict evaluator for executable closures. Failure and exhaustion have
  distinct results. The legacy success-only checker ignores both.
  """

  def ground(nil), do: {:ok, nil}
  def ground({:atom, a}), do: {:ok, {:atom, a}}
  def ground({:lam, body}), do: {:ok, {:closure, body, []}}

  def ground({:prod, a, b}) do
    with {:ok, x} <- ground(a), {:ok, y} <- ground(b), do: {:ok, {:cons, x, y}}
  end

  def ground(_), do: :error

  def computes?(fuel, f, a, b) do
    with {:ok, g} <- ground(f),
         {:ok, x} <- ground(a),
         {:ok, y} <- ground(b),
         {:ok, ^y} <- run(fuel, {:call, g, x}) do
      true
    else
      _ -> false
    end
  end

  @doc "Use :timeout only for insufficient fuel, never for a runtime error."
  def run(0, _), do: :timeout
  def run(_, {:eval, env, {:var, i}}), do: Enum.fetch(env, i)
  def run(_, {:eval, _, nil}), do: {:ok, nil}
  def run(_, {:eval, _, {:atom, a}}), do: {:ok, {:atom, a}}
  def run(_, {:eval, env, {:lam, b}}), do: {:ok, {:closure, b, env}}

  def run(n, {:eval, env, {:cons, h, t}}) do
    with {:ok, x} <- run(n - 1, {:eval, env, h}), {:ok, y} <- run(n - 1, {:eval, env, t}) do
      {:ok, {:cons, x, y}}
    end
  end

  def run(n, {:eval, env, {:app, f, x}}) do
    with {:ok, g} <- run(n - 1, {:eval, env, f}), {:ok, a} <- run(n - 1, {:eval, env, x}) do
      run(n - 1, {:call, g, a})
    end
  end

  def run(n, {:eval, env, {:ifNil, t, y, z}}) do
    with {:ok, a} <- run(n - 1, {:eval, env, t}) do
      run(n - 1, {:eval, env, if(a == nil, do: y, else: z)})
    end
  end

  def run(n, {:eval, env, {:recList, z, b}}) do
    with {:ok, a} <- run(n - 1, {:eval, env, z}), do: {:ok, {:recList, a, b, env}}
  end

  def run(n, {:call, {:closure, b, env}, a}), do: run(n - 1, {:eval, [a | env], b})
  def run(_, {:call, {:recList, z, _, _}, nil}), do: {:ok, z}

  def run(n, {:call, {:recList, _, b, env} = f, {:cons, h, t}}) do
    with {:ok, a} <- run(n - 1, {:call, f, t}) do
      run(n - 1, {:eval, [a, h, t | env], b})
    end
  end

  def run(_, _), do: :error
end
