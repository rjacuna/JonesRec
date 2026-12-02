#!/usr/bin/env bash
# Run with Emscripten activated. The sibling Flintell checkout supplies FLINT.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
FLINTELL="$(cd "${1:-$HERE/../../../../flintell}" && pwd)"
OUT="$HERE/../dist/assets/objects/evaluator"
unset CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH SDKROOT CPPFLAGS
"$FLINTELL/scripts/build-deps.sh" emscripten
PREFIX="$("$FLINTELL/scripts/prefix.sh" emscripten)"
mkdir -p "$OUT"
# GMP's large polynomial products use temporary stack storage. Check for
# overflow before an oversized calculation can corrupt the Wasm heap.
emcc -O3 "$FLINTELL/wasm-flint/flintell.c" "$HERE/website_poly.c" \
  -I"$PREFIX/include" -L"$PREFIX/lib" -lflint -lmpfr -lgmp \
  -sEXPORTED_FUNCTIONS='["_malloc","_free"]' \
  -sEXPORTED_RUNTIME_METHODS='["ccall","stringToUTF8","UTF8ToString"]' \
  -sINCOMING_MODULE_JS_API='["locateFile","wasmBinary"]' \
  -sSTACK_SIZE=4194304 -sSTACK_OVERFLOW_CHECK=2 \
  -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sENVIRONMENT=worker \
  -sEXPORT_NAME=createFlintModule -o "$OUT/flint.js"
cp "$FLINTELL/wasm-flint/LICENSE" "$OUT/LICENSE"
