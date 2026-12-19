#!/bin/bash
# Run the reusable three-point proof and the complete compact first pass.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
export STUDY_ROOT="${STUDY_ROOT:-$(cd "$here/../.." && pwd)}"
export INPUTDIR="${INPUTDIR:-$STUDY_ROOT/census}"
export COMPACT="${COMPACT:-$here/compact.zip}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python_bin="${PYTHON:-python}"
workers="${1:-5}"
scratch="$(mktemp -d "${SCRATCH:-$here}/rank-proof.XXXXXXXX")"
echo "Checking in $scratch"
cd "$scratch"
g++ -O3 -std=c++20 "$STUDY_ROOT/counts/ref/bern.cpp" -o bern
g++ -O3 -std=c++20 -Wall -Wextra -fPIC -shared "$here/spectral.cpp" -llapack -lblas -o spectral.so
"$python_bin" -B "$here/prepare.py"
"$python_bin" -B "$here/curves.py" ./bern "$here/shares.json" supports.txt 100
"$python_bin" -B "$here/compact.py" check "$workers"
