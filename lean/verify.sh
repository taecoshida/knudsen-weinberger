#!/usr/bin/env bash
# Start in a matching Mathlib environment. All project oleans go in a new directory.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p recheck
d=$(mktemp -d "$PWD/recheck/run.XXXXXXXX")
mkdir -p "$d/obj"
export LEAN_PATH="$d/obj${LEAN_PATH:+:$LEAN_PATH}" LEAN_NUM_THREADS=1
echo "Evidence $d"
exec > >(tee "$d/build.log") 2>&1
lean --version | tee "$d/version.txt"
grep -F '4.37.1' "$d/version.txt" >/dev/null
modules=(KWComplete KWSanity KWRegular KWWasserstein KWCover KWComparison KWC05Base KWScarf KWBrouwer KWC05)
date -u '+Started %FT%TZ'
for n in "${modules[@]}"; do
  echo "Building $n"
  lean -j1 -DElab.async=false -o "$d/obj/$n.olean" "$n.lean" >"$d/$n.log" 2>&1 || { tail -65 "$d/$n.log"; exit 1; }
done
lean -j1 -DElab.async=false KWAudit.lean > "$d/KWAudit.log" 2>&1 || { grep -A4 'error' "$d/KWAudit.log"; exit 1; }
python3 audit.py "$d"
leanchecker -v "${modules[@]}" > "$d/replay.log" 2>&1 || { tail -60 "$d/replay.log"; exit 1; }
cat "$d/replay.log"
for n in "${modules[@]}"; do grep -Fx "replaying $n" "$d/replay.log" >/dev/null; done
date -u '+Finished %FT%TZ'
echo "Kernel replay passed"

