#!/usr/bin/env bash
# Run inside "lake env" after a successful build. Use a separate kernel
# process for each leaf module. The common prefix would select all at once.
set -euo pipefail
export LEAN_NUM_THREADS=1
for file in SharpMetricCotype/*.lean; do
  name=${file##*/}
  mod="SharpMetricCotype.${name%.lean}"
  leanchecker -v "$mod"
  printf 'passed %s\n' "$mod"
done
leanchecker -v Statement
printf 'passed Statement\n'
