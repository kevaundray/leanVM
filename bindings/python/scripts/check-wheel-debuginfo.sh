#!/bin/sh
# Check the extension and any shared libraries maturin copied into the wheel.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for wheel in "$@"; do
    unzip -q "$wheel" '*.so*' -d "$work"
    for lib in "$work"/*/*.so*; do
        readelf -SW "$lib" > "$work/sections"
        if grep -Eq '[[:space:]]\.z?debug_[[:alnum:]_]+' "$work/sections"; then
            echo "$(basename "$wheel"): $(basename "$lib") contains debug information" >&2
            exit 1
        fi
    done
    rm -rf "${work:?}"/*
done
