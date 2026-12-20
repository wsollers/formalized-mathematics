#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
directory=$(cd -- "$1" && pwd)
shift
dry_run=false
if [[ $# -gt 0 && $1 == --dry-run ]]; then
    dry_run=true
    shift
fi
if [[ $# -ne 0 ]]; then
    printf 'Usage: build.sh [--dry-run]\n' >&2
    exit 2
fi

# Invoke children first. Quoted arrays preserve paths containing spaces.
drafts=()
if [[ "$directory" == "$repo" ]]; then
    mapfile -t drafts < "$repo/scripts/draft-authors.txt"
fi
is_draft() {
    local author
    for author in "${drafts[@]}"; do
        [[ "$1" == "${author%$'\r'}" ]] && return 0
    done
    return 1
}
shopt -s nullglob
for entry in "$directory"/*/build.sh; do
    child=${entry%/build.sh}
    is_draft "${child##*/}" && continue
    if "$dry_run"; then
        bash "$entry" --dry-run
    else
        bash "$entry"
    fi
done

targets=()
files=()
for file in "$directory"/*.lean; do
    base=${file##*/}
    is_draft "${base%.lean}" && continue
    [[ -f "${file%.lean}/build.sh" ]] || files+=("$file")
done
if [[ "$directory" != "$repo" && -f "$directory.lean" ]]; then
    files+=("$directory.lean")
fi
for file in "${files[@]}"; do
    relative=${file#"$repo"/}
    module=${relative%.lean}
    targets+=("${module//\//.}")
done
if [[ ${#targets[@]} -gt 0 ]]; then
    printf 'lake build'
    printf ' %s' "${targets[@]}"
    printf '\n'
    if ! "$dry_run"; then
        cd -- "$repo"
        lake build "${targets[@]}"
    fi
fi
