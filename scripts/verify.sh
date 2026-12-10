#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
mkdir -p .lake/release-verification
run=$(mktemp -d .lake/release-verification/run.XXXXXX)
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$run/status.tsv"' EXIT
lake build > "$run/build.log" 2>&1
lake build PaperComparator.Solution PaperComparator.Generators.Solution > "$run/solutions.log" 2>&1
lake env lean --trust=0 -DautoImplicit=false verification/Check.lean > "$run/statements.log" 2>&1
python3 verification/check.py --axiom-log "$run/statements.log"
printf 'Verification evidence saved in %s\n' "$run"
