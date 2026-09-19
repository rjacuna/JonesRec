#!/bin/bash
# JonesRec: engine colours of 8_5 at points on the GPU (precompute for the q-holonomic solver); uploads and terminates.
exec > /var/log/jonesrec.log 2>&1
set -u
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1   # one BLAS thread per worker process
source /opt/conda/etc/profile.d/conda.sh 2>/dev/null && conda activate pytorch 2>/dev/null || true
export WORK=/home/ubuntu/jonesrec PACKAGE_URI=s3://jonesrec-037997917226-usw2/jonesrec_qholo.tar.gz RESULTS_URI=s3://jonesrec-037997917226-usw2/results/qholo/
export NMAX=${NMAX:-400} POINTS=${POINTS:-480} FP32=${FP32:-1}
mkdir -p $WORK && aws s3 cp $PACKAGE_URI $WORK/package.tar.gz && cd $WORK && tar xzf package.tar.gz
pip install -q cupy-cuda12x numpy || pip install -q cupy-cuda12x numpy
nvidia-smi > gpu.log 2>&1; aws s3 cp gpu.log $RESULTS_URI/gpu.log
MJ_BACKEND=cupy MJ_CUDA_FP32=$FP32 python3 aj/qholo.py precompute 6_2 --nmax 120 --points 32 --primes 1 > smoke.log 2>&1; aws s3 cp smoke.log $RESULTS_URI/smoke.log
MJ_BACKEND=cupy MJ_CUDA_FP32=$FP32 python3 aj/qholo.py precompute 8_5 --nmax $NMAX --points $POINTS --primes 3 > precompute.log 2>&1
aws s3 cp precompute.log $RESULTS_URI/precompute.log; aws s3 cp out/qholo/ $RESULTS_URI/npz/ --recursive --exclude "*" --include "*.npz"
aws s3 cp /var/log/jonesrec.log $RESULTS_URI/jonesrec.log
[ "${KEEP_ALIVE:-0}" = 1 ] || shutdown -h now
