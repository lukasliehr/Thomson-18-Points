#!/usr/bin/env bash
# Run from any directory. Pass "build" to reconstruct from v6.xz, or "check"
# to check retained trees or those from a previous reconstruction.
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export FIXED_FOLDER="${FIXED_FOLDER:-$PWD/generated}"
case "${1:-build}" in
  build) nice python -B -u rebuild.py build v6.xz "$FIXED_FOLDER" "${WORKERS:-4}" ;;
  check) ;;
  *) echo 'Use build or check' >&2; exit 2 ;;
esac
nice python -B -u ../bridge/flip.py "${CERT:-../bridge/flip.xz}"

