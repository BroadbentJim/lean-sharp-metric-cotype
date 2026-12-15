#!/usr/bin/env bash
# Run inside "lake env" after building. leanchecker treats a module name
# as a prefix, so keep each proof module at a leaf of the import tree.
set -euo pipefail
export LEAN_NUM_THREADS=1
for file in SharpMetricCotype/*.lean SharpMetricCotype/*/*.lean Statement.lean; do
  name=${file%.lean}
  printf '%s\n' "${name//\//.}"
done | xargs -n 1 -P "${REPLAY_JOBS:-1}" bash -ec '
  leanchecker -v "$1"
  printf "passed %s\n" "$1"
' replay
