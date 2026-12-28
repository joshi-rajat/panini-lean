#!/bin/sh
set -eu
cd "$(dirname "$0")"
local_bin="$PWD/.tools/lean-4.19.0-darwin_aarch64/bin"
if [ -x "$local_bin/lake" ]; then
  export PATH="$local_bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lean 4.19.0 is required. See README.md for setup.' >&2
  exit 1
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake env lean --version
lake build Panini
lake env lean Audit.lean
