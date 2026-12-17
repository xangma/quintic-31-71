#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Quintic
out=.lake/build/lib/lean/checks
mkdir -p "$out"
lean -o "$out/Statement.olean" checks/Statement.lean
lake env lean -o "$out/Audit.olean" checks/Audit.lean
lake env lean --run checks/Replay.lean
