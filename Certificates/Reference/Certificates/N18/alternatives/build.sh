#!/usr/bin/env bash
# Build the proof kernel alone, or also build the optional proposal engines.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
dest="$(realpath -m "${DEST:-$here}")"
mkdir -p "$dest"
compiler="${CXX:-g++}"
"$compiler" -std=c++20 -O3 -march=native -fPIC -shared "$here/check18.cpp" -o "$dest/check18.so"
if [ "${1:-}" = --search ]; then
    root="${SRC:-$here/../..}"
    root="$(realpath "$root")"
    dir="$(mktemp -d "$dest/build.XXXXXX")"
    trap 'rm -rf "$dir"' EXIT
    cp "$root/zonal/fast16.cpp" "$root/zonal/minimum16.cpp" "$dir"
    cd "$dir"
    "${PYTHON:-python3}" -B "$root/zonal/prepare.py" 18 6 quick
    "${PYTHON:-python3}" -B "$root/zonal/prepare.py" 18 6
    cp lib18_6_quick.so lib18_6_stable.so "$dest"
    sed 's/grid = 32, history = 10/grid = 48, history = 15/; s/-.00110/-.00075/;s/\.000032;/.000010;/' "$here/simd.cpp" >fine.cpp
    flags=(-Ofast -march=native -mprefer-vector-width=512 -funroll-loops -std=c++20 -fPIC -shared)
    "$compiler" "${flags[@]}" "$here/simd.cpp" -o "$dest/simd.so"
    "$compiler" "${flags[@]}" fine.cpp -o "$dest/fine.so"
    "$compiler" "${flags[@]}" "$here/choose.cpp" -o "$dest/choose.so"
fi
