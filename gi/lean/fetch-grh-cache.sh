#!/usr/bin/env bash
# Download the compiled files of the GRH package (`grh-compact` at the revision in lakefile.toml),
# built on Linux x86_64 with the toolchain in lean-toolchain. Run this after
# `lake exe mathlib/cache get`. Without it, `lake build` compiles the package from source.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
url=https://github.com/FireflySentinel/selberg-class-counterexamples/releases/download/grh-compact-cache/grh-compact-72fead1-lean4.35.0-linux-x86_64.tar.zst
dest=.lake/packages/GRH/grh-compact
archive=$(mktemp)
trap 'rm -f "$archive"' EXIT
curl -sSfL --retry 5 -o "$archive" "${GRH_CACHE_URL:-$url}"
tar --zstd -xf "$archive" -C "$dest"
# Fails if Lake would still have to compile the package.
lake build --no-build Main
