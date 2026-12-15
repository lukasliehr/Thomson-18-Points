#!/usr/bin/env bash
# Compact mode regenerates rounded Gram factors. Archive mode reads stored factors.
# Every successful run requires the exact interval checks, including both split children.
set -euo pipefail
cd "$(dirname "$0")/../.."
export STUDY="$PWD" STUDY_ROOT="$PWD" PACKAGE="$PWD" SRC="$PWD" N18_DATA="$PWD/N18"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHON=python
unset LEGACY LEGACY_TREES COMPACT WRITE_LEFT KERNEL CERT
export WORKERS="${WORKERS:-8}"
stage=$(mktemp -d "${TMPDIR:-$PWD}/thomson18.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
export SCRATCH="$stage"
export INPUTDIR="$stage/inputs"
mkdir -p "$INPUTDIR"
archive="${1:-}"
direct="${2:-}"
[[ $# -le 2 && ( -z "$direct" || ( "$direct" == --direct && -d "$archive/whole" ) ) ]] || exit 2
if [[ -n "$archive" ]]; then
    archive=$(realpath "$archive")
    test -d "$archive/zonal" && test -d "$archive/fixed" && test -d "$archive/alternatives" || exit 1
    echo "Reading stored factors from $archive"
else
    echo 'Reconstructing the factors from the compact witnesses.'
fi
python -B -c 'import flint, gmpy2, sys; assert __debug__ and sys.byteorder=="little"; print(sys.version,flint.__version__,gmpy2.version())'
if [[ -z "$direct" ]]; then
    python -B -c 'import numpy, scipy; print(numpy.__version__,scipy.__version__)'
else
    echo 'Using stored factors in place of the spectral and whole-graph search.'
fi
python -B N18/proof/front.py prepare "$INPUTDIR"
# Reuse the pinned N16 Bernstein integer verifier.
cp cross/{verify.py,reference.sh} "$stage/"
path="$stage/Certificates/Reference"
mkdir -p "$path/reduction/degree" "$path/smaller/bounds"
cp counts/ref/{check.py,initial.py,bern.cpp} "$path/reduction/degree/"
cp counts/ref/check_cross.py "$path/smaller/bounds/"
bash "$stage/reference.sh" --staged
bern="$stage/bern"
run_local(){
    python -B N18/proof/front.py local
    python -B N18/bridge/deletion.py
}
run_pair(){
    python -B N18/proof/front.py anchors
    (cd threepoint && python -B replay.py "$WORKERS")
}
run_counts(){
    python -B N18/proof/front.py structure "$bern" "$stage"
    bash N18/proof/histograms.sh "$bern" "$stage/pricing"
    bash N18/maps/run.sh "$WORKERS"
}
run_solo(){
    python -B N18/typed/verify.py 7ec43f949b6be987=N18/typed/7ec.xz e2a918d7b6f87440=N18/typed/e2a.xz 732feb0c92ab30d1=N18/alternatives/732.xz
}
run_rank(){
    if [[ "$direct" == --direct ]]; then
        python -B N18/proof/direct.py "$archive/whole" "$WORKERS"
    else
        bash N18/innerwork/replay.sh "$WORKERS"
    fi
}
run_medium(){
    local stored
    if [[ -n "$archive" ]]; then
        stored="$archive/zonal"
    else
        stored="$stage/zonal"
        bash N18/innerwork/trees/recover.sh "$stored" "$WORKERS"
    fi
    python -B N18/proof/streams.py "$stored" "$WORKERS"
}
run_marked(){
    if [[ -n "$archive" ]]; then
        FIXED_FOLDER="$archive/fixed" bash N18/outerwork/replay.sh check
    else
        FIXED_FOLDER="$stage/fixed" bash N18/outerwork/replay.sh build
    fi
}
run_large(){
    local stored
    export DEST="$stage/lib" CHECK18="$stage/lib/check18.so"
    if [[ -n "$archive" ]]; then
        stored="$archive/alternatives"
        bash N18/alternatives/build.sh
    else
        stored="$stage/alternatives"
        bash N18/alternatives/build.sh --search
        python -B N18/alternatives/generate.py --output "$stored" --libraries "$DEST" --workers "$WORKERS" --skip-deletions
    fi
    python -B N18/alternatives/replay.py --evidence "$stored" --skip-deletions --recompressed --workers "$WORKERS"
}
# The order of execution has no mathematical significance. All jobs must finish.
tasks=(local pair counts solo rank medium marked large)
pids=()
for task in "${tasks[@]}"; do
    (set -e; "run_$task") > "$stage/$task.log" 2>&1 &
    pids+=("$!")
done
failed=0
for i in "${!tasks[@]}"; do
    result=0
    wait "${pids[$i]}" || result=$?
    task=${tasks[$i]}
    cat "$stage/$task.log"
    if ((result!=0)); then echo "FAILED $task ($result)" >&2; failed=1; else echo "PASS $task"; fi
done
if ((failed)); then exit 1; fi
python -B N18/proof/ledger.py
echo 'PASS all N18 finite proof obligations. See AnalyticArguments/PROOF.md for the mathematical argument.'
