#!/bin/bash
# JonesRec: one shard of the 8_5 colour precompute on a CPU instance.  Plain Ubuntu plus numpy is enough -- nothing on
# the precompute path imports Sage, which is checked in the package smoke test before launch.
#
# The budget is enforced here rather than by watching a dashboard: the instance schedules its own termination at
# MAXMIN minutes no matter what happens to the job, and the launch runs it with instance-initiated-shutdown-behavior
# set to terminate.  Spend is therefore bounded by (hourly rate) x (MAXMIN) whatever goes wrong, including a hung job.
#
# Because the cap can cut the run off mid-flight, results are uploaded as they appear, not at the end.  The engine
# persists every batch into its own SQLite, and a sync loop copies that database to S3 every SYNCSEC seconds using
# SQLite's online backup, which is safe against a writer running concurrently.  A truncated run therefore still
# returns every batch it finished.
exec > /var/log/jonesrec.log 2>&1
set -x
SHARD="__SHARD__"; TAG="__TAG__"; MAXMIN=__MAXMIN__; SYNCSEC=600
NMAX=472; POINTS=762; PRIMES=3; CHUNK=8
BUCKET=s3://jonesrec-037997917226-usw2/run8_5

shutdown -h +$MAXMIN &                       # the budget cap: fires whatever the job is doing

export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq python3-numpy curl unzip
curl -fsSL https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip -o /tmp/awscli.zip
unzip -q /tmp/awscli.zip -d /tmp && /tmp/aws/install >/dev/null 2>&1
AWS=$(command -v aws || echo /usr/local/bin/aws)

# One BLAS thread per worker: this job runs one process per batch of points, and Debian's numpy links pthread
# OpenBLAS, so without this each of the ~30 workers opens its own pool of 32 spinning threads with a GEMM buffer each.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1

W=/home/ubuntu/jr; mkdir -p $W; cd $W
$AWS s3 cp $BUCKET/jonesrec_8_5_run.tar.gz pkg.tar.gz || { echo "PACKAGE DOWNLOAD FAILED"; shutdown -h now; }
tar xzf pkg.tar.gz
# Resume.  A run is one block of bounded length, and a long job is a chain of them: state.sqlite is whatever the last
# block reached, always a superset of the packaged store, and a point already at the target colour count is skipped
# rather than recomputed.  So a block that is cut off by its own budget cap costs the next one nothing.
if $AWS s3 cp $BUCKET/state.sqlite out/jonesrec.sqlite --only-show-errors 2>/dev/null; then
  echo "resumed from state.sqlite"
else
  echo "no previous state; starting from the packaged store"
fi
python3 -c "import numpy; print('numpy', numpy.__version__)"
echo "shard $SHARD started $(date -u) on $(nproc) cores" > status.txt
$AWS s3 cp status.txt $BUCKET/$TAG.status

snapshot() {   # SQLite online backup: consistent even while the engine is writing
  python3 - <<'EOF' || return 1
import sqlite3
s = sqlite3.connect('out/jonesrec.sqlite'); d = sqlite3.connect('/tmp/snap.sqlite')
s.backup(d); d.close(); s.close()
EOF
}

( while true; do
    sleep $SYNCSEC
    snapshot && $AWS s3 cp /tmp/snap.sqlite $BUCKET/state.sqlite --only-show-errors
    $AWS s3 cp run.log $BUCKET/$TAG.log --only-show-errors 2>/dev/null
  done ) &
SYNC=$!

python3 aj/qholo.py precompute 8_5 --nmax $NMAX --points $POINTS --primes $PRIMES \
        --procs $(nproc) --chunk $CHUNK --shard $SHARD > run.log 2>&1
RC=$?

kill $SYNC 2>/dev/null
snapshot && $AWS s3 cp /tmp/snap.sqlite $BUCKET/state.sqlite
$AWS s3 cp run.log $BUCKET/$TAG.log
echo "shard $SHARD finished rc=$RC $(date -u)" >> status.txt
$AWS s3 cp status.txt $BUCKET/$TAG.status
$AWS s3 cp /var/log/jonesrec.log $BUCKET/$TAG.boot.log
shutdown -h now
