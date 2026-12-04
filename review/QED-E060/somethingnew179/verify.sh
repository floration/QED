#!/bin/sh
set -eu

usage() {
    printf 'Usage: %s [checkpoint-directory]\n' "$0"
}

if [ "$#" -gt 1 ]; then
    usage >&2
    exit 2
fi
if [ "${1-}" = '--help' ] || [ "${1-}" = '-h' ]; then
    usage
    exit 0
fi
if [ "$#" -eq 1 ] && [ -z "$1" ]; then
    usage >&2
    exit 2
fi

repo=$(CDPATH= cd -P "$(dirname "$0")" && pwd)
case ${1-} in
    '') checkpoint="$repo/.lake/qed-e060-cover" ;;
    /*) checkpoint=$1 ;;
    *) checkpoint="$(pwd -P)/$1" ;;
esac

cd "$repo"
lake build Solutions.QEDE060.Proof Solutions.QEDE060.KernelCoverGlue
lake env python3 research/qed-e060/kernel_cover.py replay "$checkpoint"
lake env sh -eu -c '
    export LEAN_PATH="$1/lib${LEAN_PATH:+:$LEAN_PATH}"
    exec lean "$2"
' qed-e060 "$checkpoint" research/qed-e060/VerifiedClaim.lean
