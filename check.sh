#!/usr/bin/env bash
# Entry point for the N=18 computer-assisted proof. See VERIFY.md.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
    "") mode=compact; [[ $# -eq 0 ]] || exit 2 ;;
    --direct|--trees) mode=$1; [[ $# -le 2 ]] || exit 2 ;;
    --local) mode=$1; [[ $# -eq 1 ]] || exit 2 ;;
    *) echo 'Usage: bash check.sh [--local | --direct [archive] | --trees [archive]]' >&2; exit 2 ;;
esac
if [[ $mode == --direct || $mode == --trees ]]; then
    input=${2:-"$root/Witnesses/archive"}
    if [[ ! -d "$input" ]]; then
        echo 'Missing witness directory. Run bash Witnesses/fetch.sh or give an archive path.' >&2
        exit 1
    fi
    archive=$(cd "$input" && pwd)
    if [[ $mode == --direct ]]; then
        (cd "$archive" && sha256sum --quiet -c "$root/Witnesses/archive.sha256")
    else
        (cd "$archive" && grep -v '  whole/' "$root/Witnesses/archive.sha256" | sha256sum --quiet -c -)
    fi
fi
cd "$root/Certificates"
sha256sum --quiet -c SHA256SUMS
export STUDY="$PWD" STUDY_ROOT="$PWD" PACKAGE="$PWD" SRC="$PWD" N18_DATA="$PWD/N18"
python -B N18/proof/rings.py
if [[ $mode == --local ]]; then
    python -B N18/proof/front.py local
    echo 'PASS local checks only. Global coverage requires a full replay.'
    exit 0
fi
python -B N18/audit/geometric_audit.py
python -B N18/audit/audit.py
case "$mode" in
    compact) exec bash N18/proof/verify.sh ;;
    --trees) exec bash N18/proof/verify.sh "$archive" ;;
    --direct) exec bash N18/proof/verify.sh "$archive" --direct ;;
esac
