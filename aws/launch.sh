#!/bin/bash
# usage: aws/launch.sh KNOT NMAX POINTS [PRIMES=3] [SHARDS=1] [MAXMIN=420] [--dry-run]
#        env: INSTANCE_TYPE=c7a.8xlarge PROCS=16 AWS_PROFILE=jonesrec-agent
#
# One command from a local store to running shards: checkpoints the store's WAL, packages the code and the store,
# uploads the package, and launches one spot instance per shard with aws/user_data_precompute.sh's placeholders
# filled in.  NMAX and POINTS are what `plan` reported for the knot -- an image script that carried numbers of its
# own once computed 472 colours where 428 were needed (1.48x per point, the cost being N^4) at 762 points where 1149
# were.  Everything a run needs to be restarted or brought back is under s3://.../run_KNOT/: package.tar.gz,
# state_KNOT-sN.sqlite per shard, and the logs.  Bring the results back with
#     aws s3 cp s3://.../run_KNOT/state_KNOT-s0.sqlite /tmp/ && python3 aj/qholo.py merge /tmp/state_KNOT-s0.sqlite
# once per shard.  Instances are tagged jonesrec-KNOT-sN, which is what the agent policy's terminate rule matches.
set -e
cd "$(dirname "$0")/.."
KNOT=$1; NMAX=$2; POINTS=$3; PRIMES=${4:-3}; SHARDS=${5:-1}; MAXMIN=${6:-420}; DRY=$7
[ -z "$KNOT" ] || [ -z "$NMAX" ] || [ -z "$POINTS" ] && { sed -n '2,4p' "$0"; exit 1; }
IT=${INSTANCE_TYPE:-c7a.8xlarge}; PROCS=${PROCS:-16}; R=us-west-2; SG=sg-026cec028505e1249
export AWS_PROFILE=${AWS_PROFILE:-jonesrec-agent}
BUCKET=s3://jonesrec-037997917226-usw2/run_$KNOT

echo "== package: code + checkpointed store (no -wal/-shm: a WAL beside a main file on another machine is corruption)"
python3 - <<'PY'
import sqlite3; c = sqlite3.connect('out/jonesrec.sqlite'); c.execute('PRAGMA wal_checkpoint(TRUNCATE)'); c.close()
PY
tar czf /tmp/jonesrec_package.tar.gz aj skein out/jonesrec.sqlite
ls -la /tmp/jonesrec_package.tar.gz | awk '{print "   " $5 " bytes"}'
[ "$DRY" = "--dry-run" ] || aws s3 cp /tmp/jonesrec_package.tar.gz $BUCKET/package.tar.gz

echo "== current Ubuntu 24.04 AMI (from the public SSM parameter, not a hardcoded id that goes stale)"
AMI=$(aws ssm get-parameter --region $R --name /aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/hvm/ebs-gp3/ami-id --query Parameter.Value --output text 2>/dev/null || echo ami-UNRESOLVED)
echo "   $AMI"

for i in $(seq 0 $((SHARDS - 1))); do
  TAG=$KNOT-s$i
  sed "s|__SHARD__|$i/$SHARDS|; s|__TAG__|$TAG|; s|__MAXMIN__|$MAXMIN|; s|__KNOT__|$KNOT|; s|__NMAX__|$NMAX|; s|__POINTS__|$POINTS|; s|__PRIMES__|$PRIMES|; s|__PROCS__|$PROCS|" \
      aws/user_data_precompute.sh > /tmp/ud_$TAG.sh
  grep -q '__' /tmp/ud_$TAG.sh && { echo "unfilled placeholder in /tmp/ud_$TAG.sh"; exit 1; }
  CMD="aws ec2 run-instances --region $R --image-id $AMI --instance-type $IT --key-name jonesrec-usw2 --security-group-ids $SG \
    --iam-instance-profile Name=jonesrec-ec2 --instance-initiated-shutdown-behavior terminate \
    --instance-market-options MarketType=spot,SpotOptions={SpotInstanceType=one-time} \
    --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=100,VolumeType=gp3}' --user-data file:///tmp/ud_$TAG.sh \
    --tag-specifications 'ResourceType=instance,Tags=[{Key=Name,Value=jonesrec-$TAG}]' \
    --query 'Instances[0].[InstanceId,Placement.AvailabilityZone]' --output text"
  echo "== shard $i of $SHARDS -> jonesrec-$TAG ($IT, $PROCS workers, $MAXMIN min cap)"
  echo "   $CMD"
  [ "$DRY" = "--dry-run" ] || eval "$CMD"
done
