#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for script in tests/run.sh tests/foundation.sh tests/algebra.sh; do
  bash -n "$script"
done
lake build
lake env lean -DwarningAsError=true tests/Regression.lean
lake env lean -DwarningAsError=true tests/Expressiveness.lean
lake env lean -DwarningAsError=true tests/Capabilities.lean
lake env lean -DwarningAsError=true tests/Algebra.lean
lake env lean -DwarningAsError=true tests/Dependent.lean
lake env lean -DwarningAsError=true tests/Indexed.lean
lake env lean -DwarningAsError=true tests/Static.lean
lake env lean -DwarningAsError=true tests/Foundation.lean
lake env lean -DwarningAsError=true tests/Relations.lean
lake env lean -DwarningAsError=true tests/Behavior.lean
lake env lean -DwarningAsError=true tests/Trace.lean
lake env lean -DwarningAsError=true tests/Visibility.lean
lake env lean -DwarningAsError=true tests/Hierarchy.lean
lake env lean -DwarningAsError=true tests/Omega.lean
lake env lean -DwarningAsError=true tests/Universes.lean
lake env lean -DwarningAsError=true --run tests/Calculus.lean
lake env lean -DwarningAsError=true --run tests/Conversion.lean
lake env lean -DwarningAsError=true --run tests/Declarations.lean
lake env lean -DwarningAsError=true --run tests/Deduction.lean
lake env lean -DwarningAsError=true --run tests/Tarski.lean
lake env lean -DwarningAsError=true --run tests/Orders.lean
lake env lean -DwarningAsError=true --run tests/Recursor.lean
bash tests/foundation.sh
bash tests/algebra.sh
lake env lean -DwarningAsError=true tests/Audit.lean

checker=.lake/build/bin/proofstt
expect_status() {
  local expected=$1 status=0
  "$checker" || status=$?
  if [[ "$status" != "$expected" ]]; then
    echo "Expected exit $expected, got $status" >&2
    exit 1
  fi
}
for example in map dependent lists assoc compose mixed family poly twice hidden exclude; do
  "$checker" --example "$example" | expect_status 0
done
"$checker" --example map | sed 's/"index": 3/"index": 2/' | expect_status 1
"$checker" --example dependent | sed 's/"index": 1/"index": 0/' | expect_status 1
"$checker" --example assoc | sed 's/"ih"/"refl"/' | expect_status 1
"$checker" --example compose | sed 's/"index": 2/"index": 0/' | expect_status 1
"$checker" --example twice | sed 's/"allL"/"exR"/' | expect_status 1
echo '{"inclusion":{"lhs":"top","rhs":"bot","proof":"refl"}}' | expect_status 1
echo '{"equation":{"lhs":"zero","rhs":"zero","proof":"ih"}}' | expect_status 1
echo '{"program":{"expr":"nil","claim":"nil","proof":"nil","extra":0}}' | expect_status 2
echo '{' | expect_status 2
echo 'All checks passed.'
