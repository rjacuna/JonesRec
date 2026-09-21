#!/bin/bash
# JonesRec: one shard of a colour precompute on a CPU instance.  Plain Ubuntu plus numpy is enough -- nothing on the
# precompute path imports Sage.  Every parameter is a placeholder that aws/launch.sh fills in; nothing here is a
# number decided by hand.
#
# The budget is enforced here rather than by watching a dashboard: the instance schedules its own termination at
# MAXMIN minutes no matter what happens to the job, and the launch runs it with instance-initiated-shutdown-behavior
# set to terminate.  Spend is therefore bounded by (hourly rate) x (MAXMIN) whatever goes wrong, including a hung job.
#
# Because the cap can cut the run off mid-flight, results are uploaded as they appear, not at the end.  The engine
# checkpoints every 25 colours into its own SQLite, and a sync loop copies that database to S3 every SYNCSEC seconds
# with SQLite's online backup, which is safe against a writer running concurrently.  The key is PER SHARD: a shared
# key was overwritten by whichever shard synced last, and the other shard's blocks were lost from S3 every ten
# minutes.  Bring the shards back with `python3 aj/qholo.py merge state_TAG.sqlite`, once per shard.
exec > /var/log/jonesrec.log 2>&1
set -x
SHARD="__SHARD__"; TAG="__TAG__"; MAXMIN=__MAXMIN__; SYNCSEC=600
KNOT="__KNOT__"; NMAX=__NMAX__; POINTS=__POINTS__; PRIMES=__PRIMES__; PROCS=__PROCS__
BUCKET=s3://jonesrec-037997917226-usw2/run_$KNOT

shutdown -h +$MAXMIN &                       # the budget cap: fires whatever the job is doing

export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq python3-numpy curl unzip
curl -fsSL https://awscli.amazonaws.com/awscli-exe-linux-x86_64.zip -o /tmp/awscli.zip
unzip -q /tmp/awscli.zip -d /tmp && /tmp/aws/install >/dev/null 2>&1
AWS=$(command -v aws || echo /usr/local/bin/aws)

# One BLAS thread per worker: this job runs one process per batch of points, and Debian's numpy links pthread
# OpenBLAS, so without this each worker opens its own pool of spinning threads with a GEMM buffer each.
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1

W=/home/ubuntu/jr; mkdir -p $W; cd $W
$AWS s3 cp $BUCKET/package.tar.gz pkg.tar.gz || { echo "PACKAGE DOWNLOAD FAILED"; shutdown -h now; }
tar xzf pkg.tar.gz
# Resume from THIS shard's state.  A run is one block of bounded length, and a long job is a chain of them:
# state_TAG.sqlite is whatever the last block reached, a superset of the packaged store, and a point already at the
# target colour count is skipped rather than recomputed.  A block cut off by its own cap costs the next one nothing.
if $AWS s3 cp $BUCKET/state_$TAG.sqlite out/jonesrec.sqlite --only-show-errors 2>/dev/null; then
  echo "resumed from state_$TAG.sqlite"
else
  echo "no previous state; starting from the packaged store"
fi
rm -f out/jonesrec.sqlite-wal out/jonesrec.sqlite-shm     # a WAL from another machine beside this main file is corruption
python3 -c "import numpy; print('numpy', numpy.__version__)"
echo "shard $SHARD of $KNOT started $(date -u) on $(nproc) cores, $PROCS workers" > status.txt
$AWS s3 cp status.txt $BUCKET/$TAG.status

snapshot() {   # SQLite online backup: consistent even while the engine is writing
  python3 - <<'PY' || return 1
import sqlite3
s = sqlite3.connect('out/jonesrec.sqlite'); d = sqlite3.connect('/tmp/snap.sqlite')
s.backup(d); d.close(); s.close()
PY
}

( while true; do
    sleep $SYNCSEC
    snapshot && $AWS s3 cp /tmp/snap.sqlite $BUCKET/state_$TAG.sqlite --only-show-errors
    $AWS s3 cp run.log $BUCKET/$TAG.log --only-show-errors 2>/dev/null
  done ) &
SYNC=$!

# --procs is the measured saturation point (aggregate throughput peaks near 16 workers and is worse at 30), not
# nproc; the batch size is left to plan_chunk, which sizes it from the memory model at the target colour.
python3 aj/qholo.py precompute $KNOT --nmax $NMAX --points $POINTS --primes $PRIMES \
        --procs $PROCS --shard $SHARD > run.log 2>&1
RC=$?

kill $SYNC 2>/dev/null
snapshot && $AWS s3 cp /tmp/snap.sqlite $BUCKET/state_$TAG.sqlite
$AWS s3 cp run.log $BUCKET/$TAG.log
echo "shard $SHARD finished rc=$RC $(date -u)" >> status.txt
$AWS s3 cp status.txt $BUCKET/$TAG.status
$AWS s3 cp /var/log/jonesrec.log $BUCKET/$TAG.boot.log
shutdown -h now
