#!/bin/sh
# Local, pinned upstream builds. No system installation or package cleanup.
set -eu
repo=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
native="$repo/out/native-reconstruction"
mkdir -p "$native/deps" "$native/install"
if [ ! -d "$native/deps/firefly-maintained/.git" ]; then
  git clone https://gitlab.com/firefly-library/firefly.git "$native/deps/firefly-maintained"
  git -C "$native/deps/firefly-maintained" checkout a352e0abe70a7df3c0fa85b35603a670de19ad8b
fi
if [ ! -d "$native/deps/finiteflow/.git" ]; then
  git clone https://github.com/peraro/finiteflow.git "$native/deps/finiteflow"
  git -C "$native/deps/finiteflow" checkout e50034ca105522b1eadd3208daafd8d13b629ea0
fi
test "$(git -C "$native/deps/firefly-maintained" rev-parse HEAD)" = a352e0abe70a7df3c0fa85b35603a670de19ad8b
test "$(git -C "$native/deps/finiteflow" rev-parse HEAD)" = e50034ca105522b1eadd3208daafd8d13b629ea0
cmake -S "$native/deps/firefly-maintained" -B "$native/build/firefly" \
  -DCMAKE_INSTALL_PREFIX="$native/install" -DCMAKE_PREFIX_PATH=/opt/homebrew \
  -DWITH_FLINT=true -DFLINT_INCLUDE_DIR=/opt/homebrew/include \
  -DFLINT_LIBRARY=/opt/homebrew/lib/libflint.dylib \
  -DGMP_INCLUDE_DIRS=/opt/homebrew/include -DGMP_LIBRARIES=/opt/homebrew/lib/libgmp.dylib \
  -DCMAKE_OSX_ARCHITECTURES=arm64 -DCMAKE_POLICY_VERSION_MINIMUM=3.5
cmake --build "$native/build/firefly" -j 2
cmake --install "$native/build/firefly"
cmake -S "$native/deps/finiteflow" -B "$native/build/finiteflow" \
  -DCMAKE_INSTALL_PREFIX="$native/install" -DCMAKE_PREFIX_PATH=/opt/homebrew \
  -DFFLOW_USE_FLINT=0 \
  -DMATHLIBINSTALL="$native/install/mathlink" \
  -DMathematica_ROOT_DIR=/Applications/Wolfram.app/Contents \
  -DCMAKE_OSX_ARCHITECTURES=arm64 -DCMAKE_POLICY_VERSION_MINIMUM=3.5
cmake --build "$native/build/finiteflow" -j 2
cmake --install "$native/build/finiteflow"
c++ -std=c++17 -O3 -Wno-deprecated-literal-operator \
  -I "$native/install/include" -I /opt/homebrew/include \
  "$repo/twobridge/native_reconstruction/firefly_kernel.cpp" \
  -L "$native/install/lib" -L /opt/homebrew/lib -lfirefly -lgmpxx -lgmp -lflint -lz \
  -Wl,-rpath,"$native/install/lib" -o "$native/install/firefly_kernel"
