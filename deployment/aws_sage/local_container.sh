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
    if [ -n "${3:-}" ]; then
      python3 - "$3" "$work" <<'VERIFY'
import hashlib,json,shutil,sys
from pathlib import Path
source,work=map(Path,sys.argv[1:])
destination=work/'wheelhouse';destination.mkdir()
for row in json.loads((source/'manifest.json').read_text()):
    name=row['filename']
    if Path(name).name!=name:raise ValueError('invalid wheel filename')
    path=source/name
    if path.stat().st_size!=row['size'] or hashlib.sha256(path.read_bytes()).hexdigest()!=row['digests']['sha256']:
        raise ValueError('wheel hash mismatch: '+name)
    shutil.copyfile(path,destination/name)
p=work/'Dockerfile';recipe=p.read_text()
recipe=recipe.replace('RUN mkdir -p /home/sage/ore_algebra', 'COPY wheelhouse /tmp/wheelhouse\nRUN mkdir -p /home/sage/ore_algebra')
recipe=recipe.replace('sage -pip install /tmp/ore-wheels/', 'sage -pip install --no-index --no-build-isolation --find-links=/tmp/wheelhouse /tmp/ore-wheels/')
p.write_text(recipe)
VERIFY
    fi
    docker --context "$context" build --platform linux/amd64 -t "$image" "$work"
    ;;
  check)
    destination="${2:?Usage: local_container.sh check /absolute/empty/output/directory}"
    mkdir -p "$destination"
    destination="$(cd "$destination" && pwd)"
    chmod g+w "$destination"
    trap 'chmod g-w "$destination"' EXIT
    # The repository is read-only. Only the explicitly selected receipt directory is writable.
    docker --context "$context" run --rm --platform linux/amd64 --network none \
      --cpus 4 --memory 6g --group-add "$(id -g)" \
      -e HOME=/tmp -e DOT_SAGE=/tmp/dot_sage -e PYTHONDONTWRITEBYTECODE=1 \
      --mount "type=bind,src=$root,dst=/workspace,readonly" \
      --mount "type=bind,src=$destination,dst=/receipts" \
      "$image" -python /workspace/deployment/aws_sage/validate_small_knots.py \
      --repository /workspace --receipt /receipts/checks.json
    ;;
  *) echo 'Usage: local_container.sh {build ARCHIVE|check OUTPUT_DIRECTORY}' >&2; exit 2 ;;
esac
