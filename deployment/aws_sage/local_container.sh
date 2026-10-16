#!/bin/bash
# Build the AMI's runtime locally; execute correctness checks only when requested.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
context=colima-jonesrec
image=jonesrec-sage:prepared
case "${1:-}" in
  build)
    archive="${2:?Usage: local_container.sh build /path/to/ore_algebra.tar.gz}"
    python3 - "$here/inputs.json" "$archive" <<'PY'
import hashlib,json,sys
from pathlib import Path
expected=json.loads(Path(sys.argv[1]).read_text())['ore_archive_sha256']
actual=hashlib.sha256(Path(sys.argv[2]).read_bytes()).hexdigest()
if actual!=expected:raise SystemExit('ore_algebra archive checksum mismatch')
PY
    work="$(mktemp -d "${TMPDIR:-/tmp}/jonesrec-image.XXXXXX")"
    trap 'rm -rf "$work"' EXIT
    cp "$archive" "$work/ore_algebra.tar.gz"
    cp "$here/Dockerfile" "$here/install_exact_ore.py" "$here/validate_environment.py" "$work/"
    docker --context "$context" build --platform linux/amd64 -t "$image" "$work"
    ;;
  check)
    destination="${2:?Usage: local_container.sh check /absolute/empty/output/directory}"
    mkdir -p "$destination"
    destination="$(cd "$destination" && pwd)"
    # The repository is read-only. Only the explicitly selected receipt directory is writable.
    docker --context "$context" run --rm --platform linux/amd64 --network none \
      --cpus 4 --memory 6g --user "$(id -u):$(id -g)" \
      -e HOME=/tmp -e DOT_SAGE=/tmp/dot_sage -e PYTHONDONTWRITEBYTECODE=1 \
      --mount "type=bind,src=$root,dst=/workspace,readonly" \
      --mount "type=bind,src=$destination,dst=/receipts" \
      "$image" -python /workspace/deployment/aws_sage/validate_small_knots.py \
      --repository /workspace --receipt /receipts/checks.json
    ;;
  *) echo 'Usage: local_container.sh {build ARCHIVE|check OUTPUT_DIRECTORY}' >&2; exit 2 ;;
esac
