#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true tests/Regression.lean
audit=$(lake env lean -DwarningAsError=true tests/Audit.lean)
printf '%s\n' "$audit"
if printf '%s\n' "$audit" | grep 'depends on axioms:' |
    sed -E 's/^.*depends on axioms: //;s/propext|Classical\.choice|Quot\.sound|\[|\]|,| //g' |
    grep -q .; then
  echo 'Unexpected axiom dependency' >&2
  exit 1
fi

checker=.lake/build/bin/proofstt
expect_status() {
  local expected=$1 status=0
  "$checker" || status=$?
  if [[ "$status" != "$expected" ]]; then
    echo "Expected exit $expected, got $status" >&2
    exit 1
  fi
}
for example in map dependent lists assoc; do
  "$checker" --example "$example" | expect_status 0
done
"$checker" --example map | sed 's/"index": 3/"index": 2/' | expect_status 1
"$checker" --example dependent | sed 's/"index": 1/"index": 0/' | expect_status 1
"$checker" --example assoc | sed 's/"ih"/"refl"/' | expect_status 1
echo '{"inclusion":{"lhs":"top","rhs":"bot","proof":"refl"}}' | expect_status 1
echo '{"equation":{"lhs":"zero","rhs":"zero","proof":"ih"}}' | expect_status 1
echo '{"program":{"expr":"nil","claim":"nil","proof":"nil","extra":0}}' | expect_status 2
echo '{' | expect_status 2
echo 'All checks passed.'
