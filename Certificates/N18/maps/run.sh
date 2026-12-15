#!/usr/bin/env bash
# Independent enumeration from the octahedron. Run in a scratch directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=${STUDY:-$(cd "$here/../.." && pwd)}
work=$(mktemp -d "${SCRATCH:-$here}/map-check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
(
  cd "${INPUTDIR:-$root/census}"
  sha256sum --quiet -c "$root/census/18-hist.sha256"
  sha256sum --quiet -c "$root/census/18-extra-hist.sha256"
)
cp "$root/special/hist18.h" "$here/tri.cpp" "$here/erase.cpp" "$work/"
(
  cd "$work"
  echo '93c202134f1b0be490b1807afaefc678ad60ba6399752adac0b81b27ed0d0ef3  hist18.h' | sha256sum -c
  g++ -std=c++20 -O3 -march=native tri.cpp -o tri
  g++ -std=c++20 -O3 -march=native -fopenmp erase.cpp -o erase
  ./tri
  ./erase "${1:-6}" "${INPUTDIR:-$root/census}"
)
