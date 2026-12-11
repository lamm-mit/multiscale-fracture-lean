#!/usr/bin/env bash
# One-command check of the Lean library:
#   1. `lake build` of the whole library succeeds,
#   2. Lean reports no declaration that uses `sorry`,
#   3. every theorem of the library depends only on the three standard axioms
#      propext, Classical.choice, Quot.sound (scripts/Audit.lean).
# Usage, from anywhere:  bash scripts/check_build.sh
set -uo pipefail
cd "$(dirname "$0")/.."
log=$(mktemp)
echo "== 1/3 lake build"
if ! lake build 2>&1 | tee "$log"; then
  echo "FAIL: lake build failed"; exit 1
fi
echo "== 2/3 sorry"
if grep -q "declaration uses 'sorry'" "$log"; then
  grep "declaration uses 'sorry'" "$log"
  echo "FAIL: some declaration uses sorry"; exit 1
fi
echo "no declaration uses sorry"
echo "== 3/3 axioms"
alog=$(mktemp)
if ! lake env lean scripts/Audit.lean 2>&1 | tee "$alog"; then
  echo "FAIL: audit did not run or found non-standard axioms"; exit 1
fi
if ! grep -q "audit: OK" "$alog" || grep -q "error" "$alog"; then
  echo "FAIL: audit"; exit 1
fi
echo "PASS: build OK, no sorry, standard axioms only"
