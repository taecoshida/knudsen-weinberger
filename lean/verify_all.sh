#!/usr/bin/env bash
# Run in a matching Mathlib environment. No network setup is performed here.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p recheck
trace=$(mktemp "$PWD/recheck/session.XXXXXXXX")
bash ./verify.sh | tee "$trace"
d=$(sed -n '1s/^Evidence //p' "$trace")
test -n "$d" && test -f "$d/replay.log" || exit 1
export LEAN_PATH="$d/obj${LEAN_PATH:+:$LEAN_PATH}" LEAN_NUM_THREADS=1
python3 semantic.py "$d"
printf 'Build, replay and semantic checks passed. Logs in %s\n' "$d"

