#!/usr/bin/env bash
# Run in the matching Lean/Mathlib environment described in README.md.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
bash lean/verify_all.sh
sha256sum --quiet -c SHA256SUMS
