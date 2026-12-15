#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ERL_FLAGS="${ERL_FLAGS:-+S 2:2}"
checker=.lake/build/bin/algebra
dir=$(mktemp -d .lake/replay.XXXXXXXX)
trap 'rm -f "$dir/requests" "$dir/elixir" "$dir/lean"; rmdir "$dir"' EXIT
elixir elixir/test/replay.exs "$dir"
"$checker" --batch < "$dir/requests" > "$dir/lean"
diff -u "$dir/lean" "$dir/elixir"
"$checker" --example parity | elixir elixir/check.exs
elixir elixir/example.exs | "$checker"
elixir elixir/witness.exs | "$checker"

check_generated() {
  local file=$1 expected=$2
  elixir "$file" > "$dir/requests"
  "$checker" --batch < "$dir/requests" > "$dir/lean"
  test "$(grep -c '^accepted$' "$dir/lean")" = "$expected"
  test "$(wc -l < "$dir/lean" | tr -d ' ')" = "$expected"
  printf '%s accepted proofs from %s\n' "$expected" "$file"
}
check_generated elixir/test/surface.exs 12
check_generated elixir/test/functions.exs 19
check_generated elixir/test/dependent.exs 23
check_generated elixir/test/indexed.exs 7
