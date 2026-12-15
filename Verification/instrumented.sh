#!/usr/bin/env bash
# Run the same full direct check with extra diagnostics for C++ integer operations.
set -euo pipefail
export REAL_GXX
REAL_GXX=$(command -v g++)
tools=$(mktemp -d)
trap 'rm -rf -- "$tools"' EXIT
cat > "$tools/g++" <<'COMPILER'
#!/usr/bin/env bash
exec "$REAL_GXX" "$@" -fsanitize=signed-integer-overflow,shift,integer-divide-by-zero -fno-sanitize-recover=all
COMPILER
chmod +x "$tools/g++"
export PATH="$tools:$PATH"
unset CXX
bash "$(dirname "$0")/../check.sh" --direct "$@"
