#!/usr/bin/env bash
# Install the optional v1.0.0 direct witnesses from GitHub or four local tar files.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
if (($# > 1)); then echo 'Usage: bash Witnesses/fetch.sh [directory-of-tars]' >&2; exit 2; fi
if [[ -e "$here/archive" || -L "$here/archive" ]]; then
    echo 'Checking the existing Witnesses/archive directory.'
    (cd "$here/archive" && sha256sum --quiet -c "$here/archive.sha256")
    echo 'Verified all stored witnesses.'
    exit 0
fi
stage=$(mktemp -d "$here/.download.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
if (($# == 1)); then
    assets=$(cd "$1" && pwd)
else
    assets="$stage/files"
    mkdir "$assets"
    gh release download v1.0.0 --repo lukasliehr/Thomson-18-Points \
        --pattern 'thomson18-*.tar' --dir "$assets"
fi
(cd "$assets" && sha256sum -c "$here/SHA256SUMS")
mkdir "$stage/archive"
for kind in alternatives fixed whole zonal; do
    tar --extract --file="$assets/thomson18-$kind.tar" --directory="$stage/archive" \
        --no-same-owner --no-same-permissions
done
(cd "$stage/archive" && sha256sum --quiet -c "$here/archive.sha256")
mv -T "$stage/archive" "$here/archive"
echo 'Verified all stored witnesses. Run bash check.sh --direct from the repository root.'
