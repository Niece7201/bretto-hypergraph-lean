#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

lake build

python3 scripts/source_check.py

# A proved theorem must not depend (transitively) on a sorry'd statement or on
# any axiom outside the three standard Lean axioms. The checker enumerates
# every declaration in a `Bretto.*` module from the compiled environment (not
# by regex over source), including `Statements` modules, and runs
# `Lean.collectAxioms` on each.
python3 scripts/axiom_check.py

echo "check: build green; all Bretto modules imported; source scan clean; axiom audit clean"
