#!/usr/bin/env bash
# Compatibility entry point for the deterministic paper.
set -euo pipefail
cd "$(dirname "$0")/.."
exec ./scripts/replay.sh seeded-gcd "$@"
