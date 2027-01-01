#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=2 LAKE_ARTIFACT_CACHE=true
cache="$HOME/.cache/formalized-mathematics"
export LAKE_CACHE_DIR="$cache/lean"
mkdir -p -m 700 "$LAKE_CACHE_DIR"

case "${1:-}" in
    restore)
        shift
        command=(python3 scripts/lean_cache.py restore "$@")
        seconds=600
        ;;
    check)
        if [[ $# != 2 || ! $2 =~ ^[[:alpha:]_][[:alnum:]_]*(\.[[:alpha:]_][[:alnum:]_]*)+$ ||
              ! -f ${2//.//}.lean ]]; then
            echo "Expected one existing book module, e.g. Kinsey.TopologyOfSurfaces.Chapter05.Trees" >&2
            exit 2
        fi
        # :deps prepares imports, not the selected proof. Never allow a
        # missing dependency to turn a local edit into a cold library build.
        command=(bash -ec '
            lake build --no-build "+$1:deps" || {
                status=$?
                if [[ $status == 3 ]]; then
                    echo "Dependencies not warm. Restore the author or defer to CI." >&2
                fi
                exit "$status"
            }
            exec lake build "+$1"
        ' lean-check "$2")
        seconds=120
        ;;
    *)
        echo "Usage: bash scripts/lean-local.sh {restore AUTHOR... | check Author.Book.Module}" >&2
        exit 2
        ;;
esac

if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    echo "Missing Mathlib binaries. Fetch the pinned Mathlib cache before using local checks." >&2
    exit 3
fi
exec 9>"$cache/lean-local.lock"
flock -n 9 || { echo "Another local Lean operation is active; deferring." >&2; exit 75; }
exec systemd-run --user --scope --quiet -p MemoryHigh=4G -p MemoryMax=6G \
    -p MemorySwapMax=0 -p "RuntimeMaxSec=${seconds}s" \
    taskset -c 0,2 nice -n 15 ionice -c 3 timeout -k 5s "$((seconds - 5))s" "${command[@]}"
