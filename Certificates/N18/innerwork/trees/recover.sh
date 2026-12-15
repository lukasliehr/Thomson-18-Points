#!/bin/bash
# Recover only the 53 subsequent streams. Verification remains a separate step.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export STUDY_ROOT="${STUDY_ROOT:-$(cd "$here/../../.." && pwd)}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHON="${PYTHON:-python}"
destination="${1:?Supply a destination with no pre-existing witness streams}"
mkdir -p "$destination"
destination="$(cd "$destination" && pwd)"
workers="${2:-5}"
scratch="$(mktemp -d "${SCRATCH:-$here}/tree-proof.XXXXXXXX")"
echo "Recovering in $scratch"
cd "$scratch"
cp "$STUDY_ROOT/zonal/fast16.cpp" "$STUDY_ROOT/zonal/minimum16.cpp" .
"$PYTHON" -B "$STUDY_ROOT/zonal/prepare.py" 18 6
"$PYTHON" -B "$STUDY_ROOT/zonal/prepare.py" 18 6 quick
"$PYTHON" -B "$here/regenerate.py" unpack "$here/shapes.zip" "$workers" "$destination"
