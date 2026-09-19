#!/bin/bash
# JonesRec 8_5: pilot prime (full box) then the batch on the pilot's cells, all on this box; terminates itself at the end.
exec > /var/log/jonesrec.log 2>&1
set -u
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1   # one BLAS thread per worker process
source /opt/conda/etc/profile.d/conda.sh 2>/dev/null && conda activate pytorch 2>/dev/null || true
export PM_BACKEND=cupy PYTHON=python3 WORK=/home/ubuntu/jonesrec
export PACKAGE_URI=s3://jonesrec-037997917226-usw2/jonesrec_8_5_pmbasis.tar.gz RESULTS_URI=s3://jonesrec-037997917226-usw2/results/8_5/
export KNOT_JSON=8_5_cjones.json ORDER=10 TAG=8_5_pm
mkdir -p $WORK && aws s3 cp $PACKAGE_URI $WORK/package.tar.gz && cd $WORK && tar xzf package.tar.gz
pip install -q cupy-cuda12x numpy || pip install -q cupy-cuda12x numpy
PM_BACKEND=cupy python3 bench_kernels.py > bench.log 2>&1; aws s3 cp bench.log $RESULTS_URI/bench.log
# pilot: prime 0, full box, 52 windows
SKIP_INSTALL=1 PRIMES="0" PAR=1 PM_GPU_MEM=40e9 ARGS="--dmax=84 --cells=8_5_cells10_m42.json --windows=52 --ckpt=/home/ubuntu/jonesrec/ck_p0" bash runpod/pod_run.sh
# batch: primes 1..12 on the pilot's cells, 8 at a time, 39 windows
if [ -f $WORK/8_5_pm_p0.json ]; then
  SKIP_INSTALL=1 PRIMES="1 2 3 4 5 6 7 8 9 10 11 12" PAR=8 PM_GPU_MEM=8e9 PILOT_URI=$WORK/8_5_pm_p0.json ARGS="--windows=39" bash runpod/pod_run.sh
fi
aws s3 cp /var/log/jonesrec.log $RESULTS_URI/jonesrec.log
[ "${KEEP_ALIVE:-0}" = 1 ] || shutdown -h now
