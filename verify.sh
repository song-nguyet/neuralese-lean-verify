#!/data/user/0/ai.antigem/files/usr/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -m unittest discover -s tests -v
LEAN_BIN="${LEAN_BIN:-$HOME/projects/lean4/build/release/stage1/bin}"
python3 scripts/audit.py --lean-bin "$LEAN_BIN"
LEAN_PATH="$PWD/.lake/audit-stage1/build/lib/lean" "$LEAN_BIN/lean" tests/JEPA_RidgeSmoke.lean
