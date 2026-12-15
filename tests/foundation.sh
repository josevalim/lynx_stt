#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export ERL_FLAGS="${ERL_FLAGS:-+S 2:2}"
checker=.lake/build/bin/foundation
dir=$(mktemp -d .lake/foundation.XXXXXXXX)
trap 'rm -f "$dir/requests" "$dir/expected" "$dir/result"; rmdir "$dir"' EXIT
elixir elixir/test/foundation.exs "$dir"
"$checker" --batch < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
elixir elixir/behavior.exs | "$checker"
elixir elixir/closure.exs | "$checker"
elixir elixir/growing.exs | "$checker"
"$checker" --example growing | elixir elixir/foundation.exs
"$checker" --example identityIn | elixir elixir/foundation.exs
for name in composition map depWitness depBeta depJ; do
  .lake/build/bin/algebra --example "$name"
done > "$dir/requests"
"$checker" --batch --legacy < "$dir/requests" > "$dir/expected"
elixir elixir/foundation.exs --batch --legacy < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
test "$(grep -c '^accepted$' "$dir/result")" = 5
echo "Both checkers also verified five transferred certificates."

# The two conversions may use different proof steps. Check both directions.
for name in emptyDomain onlyNil wideDomain; do
  "$checker" --example "$name" | "$checker" --plain-total
done > "$dir/requests"
elixir elixir/foundation.exs --batch < "$dir/requests" > "$dir/result"
test "$(grep -c '^accepted$' "$dir/result")" = 3
"$checker" --example wideDomain | elixir elixir/foundation.exs --plain-total | "$checker"
"$checker" --example project > "$dir/requests"
for cli in lean elixir; do
  if [[ "$cli" = lean ]]; then run=("$checker"); else run=(elixir elixir/foundation.exs); fi
  status=0
  "${run[@]}" --plain-total < "$dir/requests" 2> "$dir/result" || status=$?
  test "$status" = 1 && grep -qx 'rejected' "$dir/result" || exit 1
done
echo "Totality conversion checked for all three cases and an unrelated theorem."

for name in project idTotal map identityIn beta thunks induction parity oldMap; do
  "$checker" --example "$name"
  "$checker" --example "$name" | "$checker" --constant-body
done > "$dir/requests"
elixir elixir/test/constant_body.exs < "$dir/requests"
"$checker" --batch < "$dir/requests" > "$dir/result"
test "$(grep -c '^accepted$' "$dir/result")" = 18
.lake/build/bin/algebra --example depBeta | "$checker" --constant-body --legacy | "$checker"
bad='{"prior":[],"main":{"lhs":"bot","rhs":"bot","proof":[]}}'
status=0
echo "$bad" | "$checker" --constant-body > "$dir/result" 2> "$dir/expected" || status=$?
test "$status" = 1
test ! -s "$dir/result"

for command in lean elixir; do
  if [[ "$command" == lean ]]; then
    reflect=("$checker" --reflect)
  else
    reflect=(elixir elixir/foundation.exs --reflect)
  fi
  status=0
  echo "$bad" | "${reflect[@]}" > "$dir/result" 2> "$dir/expected" || status=$?
  test "$status" = 1
  test ! -s "$dir/result"
done

elixir elixir/test/levels.exs "$dir"
"$checker" --batch --levels < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
elixir elixir/levels.exs | "$checker" --levels
elixir elixir/higher.exs | "$checker" --levels
lake env lean -DwarningAsError=true --run tests/Higher.lean | elixir elixir/test/higher.exs
"$checker" --example graph --levels | elixir elixir/foundation.exs --levels
"$checker" --example addZero --levels --shared | elixir elixir/foundation.exs --levels
"$checker" --example funExt --levels --shared | "$checker" --levels
elixir elixir/cantor.exs | "$checker" --levels
elixir elixir/tarski.exs package | "$checker" --levels
"$checker" --example typeBeta --levels --shared | elixir elixir/foundation.exs --levels

elixir elixir/test/omega.exs "$dir"
"$checker" --batch --omega < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
elixir elixir/omega.exs | "$checker" --omega
elixir elixir/omega.exs quote | "$checker" --omega
"$checker" --example rebox --omega | elixir elixir/foundation.exs --omega
for name in tower identity graph fixed quote; do
  "$checker" --example "$name" --omega | "$checker" --without-boxes
done > "$dir/requests"
"$checker" --batch --omega < "$dir/requests" > "$dir/expected"
elixir elixir/foundation.exs --batch --omega < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
test "$(grep -c '^accepted$' "$dir/result")" = 5
echo "Both checkers verified five box-free claims."
bad='{"omega":{"lhs":"bot","rhs":"bot","proof":[]}}'
status=0
echo "$bad" | "$checker" --without-boxes > "$dir/result" 2> "$dir/expected" || status=$?
test "$status" = 1
test ! -s "$dir/result"

elixir elixir/test/universes.exs "$dir"
"$checker" --batch --universes < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
elixir elixir/universes.exs | "$checker" --universes
elixir elixir/universes.exs beta | "$checker" --universes
elixir elixir/universes.exs copy | "$checker" --universes
elixir elixir/universes.exs room | "$checker" --universes
elixir elixir/universes.exs interpret | "$checker" --universes
elixir elixir/universes.exs reflect | "$checker" --universes
elixir elixir/universes.exs prop | "$checker" --universes
elixir elixir/universes.exs quotient | "$checker" --universes
elixir elixir/universes.exs vector | "$checker" --universes
elixir elixir/calculus.exs vector | "$checker" --derive --universes | elixir elixir/calculus.exs check-vector
elixir elixir/calculus.exs > "$dir/requests"
"$checker" --derive --universes < "$dir/requests" | elixir elixir/calculus.exs check
"$checker" --derive --universes --type < "$dir/requests" | elixir elixir/calculus.exs check-type
status=0
sed 's/"fuel":24/"fuel":0/' "$dir/requests" | "$checker" --derive --universes > "$dir/result" 2> "$dir/expected" || status=$?
test "$status" = 1
test ! -s "$dir/result"
grep -q '^unresolved$' "$dir/expected"
status=0
echo '{"height":0,"fuel":4,"goal":{"form":{"a":"void","i":0}},"trust":true}' |
  "$checker" --derive --universes > "$dir/result" 2> "$dir/expected" || status=$?
test "$status" = 2
test ! -s "$dir/result"
"$checker" --example proofId --universes | elixir elixir/foundation.exs --universes
"$checker" --example copy | "$checker" --reflect | elixir elixir/foundation.exs --universes
"$checker" --example growing | elixir elixir/foundation.exs --reflect | "$checker" --universes
.lake/build/bin/algebra --example depBeta | "$checker" --reflect --legacy | elixir elixir/foundation.exs --universes
.lake/build/bin/algebra --example depBeta | elixir elixir/foundation.exs --reflect --legacy | "$checker" --universes
"$checker" --example reflectBack --universes | elixir elixir/foundation.exs --universes
"$checker" --example liftDomain --universes | elixir elixir/foundation.exs --universes
"$checker" --example noncomputable --universes | elixir elixir/foundation.exs --universes
"$checker" --example polyFormation --universes | elixir elixir/foundation.exs --universes
"$checker" --example treeInduction --universes | elixir elixir/foundation.exs --universes
for name in outer small0 polyId copySpec noncomputable; do
  "$checker" --example "$name" --universes | "$checker" --without-boxes --universes
done > "$dir/requests"
"$checker" --batch --universes < "$dir/requests" > "$dir/expected"
elixir elixir/foundation.exs --batch --universes < "$dir/requests" > "$dir/result"
diff -u "$dir/expected" "$dir/result"
test "$(grep -c '^accepted$' "$dir/result")" = 5
echo "Both checkers verified five translated universe proofs."
bad='{"universes":{"levels":[],"lhs":"bot","rhs":"bot","proof":[]}}'
status=0
echo "$bad" | "$checker" --without-boxes --universes > "$dir/result" 2> "$dir/expected" || status=$?
test "$status" = 1
test ! -s "$dir/result"

for source in elixir/test/native.exs elixir/test/native_programs.exs; do
  elixir "$source" > "$dir/requests"
  "$checker" --batch < "$dir/requests" > "$dir/result"
  awk '{ print "accepted" }' "$dir/requests" > "$dir/expected"
  test -s "$dir/expected"
  diff -u "$dir/expected" "$dir/result"
  echo "$(grep -c '^accepted$' "$dir/result") accepted native proofs from $source"
done
