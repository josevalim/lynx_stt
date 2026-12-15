Code.require_file("lib/proof_stt/foundation.exs", __DIR__)

alias ProofSTT.Foundation.{Checker, Derive, Eliminate, Levels, Omega, Universes, UniverseProof}

check = fn
  line, ["--universes"] -> Universes.check(line)
  line, ["--omega"] -> Omega.check(line)
  line, ["--levels"] -> Levels.check(line)
  line, args -> Checker.check(line, "--legacy" in args)
end

case System.argv() do
  ["--plain-total"] ->
    with {:ok, bundle} <- Checker.decode(IO.read(:stdio, :eof), false),
         {:converted, {:ok, result}} <- {:converted, Eliminate.convert(bundle)} do
      IO.puts(Derive.export(result))
    else
      :error ->
        IO.puts(:stderr, "invalid certificate format")
        System.halt(2)

      {:converted, :error} ->
        IO.puts(:stderr, "rejected")
        System.halt(1)
    end

  ["--reflect" | mode] when mode in [[], ["--legacy"]] ->
    case Checker.decode(IO.read(:stdio, :eof), "--legacy" in mode) do
      {:ok, bundle} ->
        unless Checker.valid?(bundle) do
          IO.puts(:stderr, "rejected")
          System.halt(1)
        end

        IO.puts(UniverseProof.export(UniverseProof.reflect_program(bundle)))

      :error ->
        IO.puts(:stderr, "invalid certificate format")
        System.halt(2)
    end

  ["--batch" | mode]
  when mode in [[], ["--legacy"], ["--levels"], ["--omega"], ["--universes"]] ->
    for line <- IO.stream(:stdio, :line), String.trim(line) != "" do
      IO.puts(check.(line, mode))
    end

  mode when mode in [[], ["--legacy"], ["--levels"], ["--omega"], ["--universes"]] ->
    case check.(IO.read(:stdio, :eof), mode) do
      :accepted ->
        IO.puts("accepted")

      :rejected ->
        IO.puts("rejected")
        System.halt(1)

      :invalid ->
        IO.puts(:stderr, "invalid certificate format")
        System.halt(2)
    end

  _ ->
    IO.puts(
      :stderr,
      "usage: elixir elixir/foundation.exs [--batch] [--legacy | --levels | --omega | --universes] or --plain-total or --reflect [--legacy]"
    )

    System.halt(2)
end
