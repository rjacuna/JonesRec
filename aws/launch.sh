#!/bin/bash
# usage: aws/launch.sh spot|ondemand [--dry-run] [INSTANCE_TYPE=g5.2xlarge] [USER_DATA=aws/user_data_qholo.sh]
#        (us-west-2, Deep Learning AMI, terminates on shutdown)
MODE=${1:-spot}; DRY=${2:-}; IT=${INSTANCE_TYPE:-g5.2xlarge}; UD=${USER_DATA:-aws/user_data_qholo.sh}
AMI=ami-0ca70308d230e8a6e; R=us-west-2; SG=sg-026cec028505e1249; export AWS_PROFILE=${AWS_PROFILE:-jonesrec-agent}
MARKET=""; [ "$MODE" = spot ] && MARKET="--instance-market-options MarketType=spot,SpotOptions={SpotInstanceType=one-time}"
CMD="aws ec2 run-instances --region $R --image-id $AMI --instance-type $IT --key-name jonesrec-usw2 --security-group-ids $SG \
  --iam-instance-profile Name=jonesrec-ec2 --instance-initiated-shutdown-behavior terminate $MARKET \
  --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=100,VolumeType=gp3}' --user-data file://$UD \
  --tag-specifications 'ResourceType=instance,Tags=[{Key=Name,Value=jonesrec-qholo}]' --query 'Instances[0].[InstanceId,Placement.AvailabilityZone]' --output text"
echo "$CMD"; [ "$DRY" = "--dry-run" ] && exit 0
eval "$CMD"
