#!/bin/sh
set -eu

lean_command=${1:-lean}
case "$lean_command" in
  /*) ;;
  */*) lean_command="$PWD/$lean_command" ;;
esac

cd "$(dirname "$0")"
lean=$(command -v "$lean_command")
build=$(mktemp -d "${TMPDIR:-/tmp}/lean-parity-check.XXXXXXXX")
trap 'rm -rf "$build"' EXIT

export LEAN_PATH="$build"
"$lean" --version
for module in WeightedWords FirstOccurrence FirstImbalance Normalize Periods \
  PeriodWords SignedWords WordRecurrence ParityTheorem
do
  printf 'Checking %s.lean\n' "$module"
  "$lean" --trust=0 -o "$build/$module.olean" "$module.lean"
done

printf 'Checking examples and theorem dependencies\n'
"$lean" --trust=0 Examples.lean
