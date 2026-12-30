#!/data/user/0/ai.antigem/files/usr/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
./.lake/build/bin/neuralese-verify
if grep -rnE '^\s*axiom\b|\bsorry\b' NeuraleseVerify; then
  echo "ERROR: found axiom/sorry in Lean sources" >&2
  exit 1
fi
lake env lean AxiomAudit.lean
