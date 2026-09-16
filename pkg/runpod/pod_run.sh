#!/bin/bash
# Runs inside a RunPod pod (or anywhere): fetch the package, run the assigned primes (PAR at a time), upload each result
# as soon as it lands, then stop the pod.  Configuration by environment variables:
#   PACKAGE_URI   s3://bucket/jonesrec_8_5_pmbasis.tar.gz  (or a local path)      [required]
#   RESULTS_URI   s3://bucket/results/8_5/                  (or a local directory) [required]
#   PRIMES        "0 1 2"            prime indices (pmbasis --prime)               [required]
#   KNOT_JSON     8_5_cjones.json    ORDER 10   ARGS "--dmax=84 --cells=8_5_cells10_m42.json --windows=52"
#   PILOT_URI     s3://.../8_5_p0.json  optional: use --cells-from=<pilot> (drops --dmax/--cells from ARGS)
#   PAR           concurrent primes in this pod (default 1);  PM_BACKEND (default cupy), PM_GPU_MEM (default 80e9/(PAR+1))
#   TAG           result-file prefix (default 8_5_pm);  STOP_WHEN_DONE=1 removes the pod at the end (needs RUNPOD_API_KEY)
#   PYTHON        interpreter for pmbasis.py (default python3; e.g. "sage -python" for a local test)
set -uo pipefail
: "${PACKAGE_URI:?}" "${RESULTS_URI:?}" "${PRIMES:?}"
KNOT_JSON=${KNOT_JSON:-8_5_cjones.json}; ORDER=${ORDER:-10}; ARGS=${ARGS:---dmax=84 --cells=8_5_cells10_m42.json --windows=52}
PAR=${PAR:-1}; TAG=${TAG:-8_5_pm}; export PM_BACKEND=${PM_BACKEND:-cupy}; PYTHON=${PYTHON:-python3}
export PM_GPU_MEM=${PM_GPU_MEM:-$(python3 -c "print(int(80e9/($PAR+1)))")}
WORK=${WORK:-/workspace/jonesrec}; mkdir -p "$WORK" && cd "$WORK"
copy() {   # copy SRC DST, either side may be s3://
  case "$1$2" in *s3://*) aws s3 cp "$1" "$2" ;; *) mkdir -p "$(dirname "$2")"; cp "$1" "$2" ;; esac
}
if [ "${SKIP_INSTALL:-0}" != 1 ]; then
  pip install -q numpy awscli >/dev/null 2>&1
  [ "$PM_BACKEND" = cupy ] && pip install -q cupy-cuda12x >/dev/null 2>&1
fi
copy "$PACKAGE_URI" ./package.tar.gz && tar xzf package.tar.gz
if [ -n "${PILOT_URI:-}" ]; then
  copy "$PILOT_URI" ./pilot.json
  ARGS="$(echo "$ARGS" | sed -E 's/--dmax=[0-9]+//; s/--cells=[^ ]+//') --cells-from=pilot.json"
fi
echo "pod $(hostname): primes [$PRIMES] PAR=$PAR backend=$PM_BACKEND gpu_mem=$PM_GPU_MEM args: $ARGS"
nvidia-smi --query-gpu=name,memory.total --format=csv,noheader 2>/dev/null || true
run_one() {
  i=$1; out="${TAG}_p${i}.json"; log="${TAG}_p${i}.log"
  echo "[$(date -u +%FT%TZ)] prime $i start" >> "$log"
  $PYTHON pmbasis.py "$KNOT_JSON" "$ORDER" $ARGS --prime="$i" --out="$out" >> "$log" 2>&1
  rc=$?
  echo "[$(date -u +%FT%TZ)] prime $i exit $rc" >> "$log"
  [ -f "$out" ] && copy "$out" "${RESULTS_URI%/}/$out"
  copy "$log" "${RESULTS_URI%/}/$log"
}
export -f run_one copy; export KNOT_JSON ORDER ARGS TAG RESULTS_URI PYTHON
echo $PRIMES | tr ' ' '\n' | xargs -P "$PAR" -I{} bash -c 'run_one {}'
echo "all primes done on $(hostname)"
if [ "${STOP_WHEN_DONE:-0}" = 1 ] && [ -n "${RUNPOD_POD_ID:-}" ]; then runpodctl remove pod "$RUNPOD_POD_ID" || true; fi
