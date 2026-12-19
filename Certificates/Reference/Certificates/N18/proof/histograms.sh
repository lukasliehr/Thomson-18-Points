#!/usr/bin/env bash
set -euo pipefail
bern=$1;work=$2
mkdir -p "$work/certs"
for d in 3 4 5 6 11 12 13 14 15; do
    cert="special/certs/prop$d.json"
    cp "$cert" "$work/certs/"
    python -B special/verify_hist.py "$bern" "$cert" | tee "$work/certs/cert$d.log"
done
cp special/make_header.py "$work/"
(cd "$work" && python -B make_header.py 3 4 5 6 11 12 13 14 15)
cmp special/hist18.h "$work/hist18.h"
echo 'PASS all nine histogram tests, exact header identical'
