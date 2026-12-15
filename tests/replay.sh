#!/usr/bin/env bash
# Replay the whole library in a fresh Lean kernel environment. Each CLI
# has a separate main declaration, so check its additions independently.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env leanchecker -v --fresh ProofSTT
for entry in Main AlgebraMain FoundationMain; do
  lake env leanchecker -v "$entry"
done
