"""Read-only scoped-session checks plus an EC2 launch dry-run.

Run with the installed AWS CLI Python runtime; no CLI commands or credential
values are invoked/printed. This fallback is used while the MCP session is
expired. No instance or S3 object is created.
"""
import concurrent.futures
import json
from pathlib import Path
from awscli.botocore.session import Session


def main():
    session = Session(profile='jonesrec')
    clients = {name: session.create_client(name, region_name='us-west-2')
               for name in ['sts', 'ec2', 'ssm', 's3', 'iam']}
    identity = clients['sts'].get_caller_identity()
    expected = 'arn:aws:sts::037997917226:assumed-role/JonesRecOperator/jonesrec-local'
    if identity['Arn'] != expected:
        raise RuntimeError('Refusing checks under an unexpected identity')
    ec2 = clients['ec2']

    def instances():
        return sum(len(r['Instances'])
                   for page in ec2.get_paginator('describe_instances').paginate()
                   for r in page['Reservations'])

    def managed():
        return sum(len(p['InstanceInformationList']) for p in
                   clients['ssm'].get_paginator('describe_instance_information').paginate())

    def bucket():
        clients['s3'].list_objects_v2(Bucket='jonesrec-037997917226-usw2',
                                     Prefix='activation-check/', MaxKeys=1)
        return True

    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        counts = list(pool.map(lambda fn: fn(), [instances, managed, bucket]))
    iam = clients['iam']
    try:
        iam.list_users(MaxItems=1)
    except iam.exceptions.ClientError as error:
        if error.response['Error']['Code'] not in ['AccessDenied', 'AccessDeniedException']:
            raise
    else:
        raise RuntimeError('Unexpected IAM inventory permission')

    image_id = 'ami-03d70b8354a16a8bc'
    image = ec2.describe_images(ImageIds=[image_id])['Images'][0]
    if image['OwnerId'] != '099720109477':
        raise RuntimeError('Pinned image owner changed')
    try:
        ec2.run_instances(
            ImageId=image_id, InstanceType='r8i.8xlarge', MinCount=1, MaxCount=1,
            SubnetId='subnet-ca3fc9bd', SecurityGroupIds=['sg-026cec028505e1249'],
            IamInstanceProfile={'Name': 'JonesRecCompute'},
            MetadataOptions={'HttpTokens': 'required', 'HttpEndpoint': 'enabled'},
            BlockDeviceMappings=[{'DeviceName': image['RootDeviceName'], 'Ebs': {
                'VolumeType': 'gp3', 'VolumeSize': 64, 'Iops': 3000,
                'Throughput': 125, 'Encrypted': True, 'DeleteOnTermination': True}}],
            TagSpecifications=[{'ResourceType': kind, 'Tags': [
                {'Key': 'Project', 'Value': 'JonesRec'}]}
                for kind in ['instance', 'volume', 'network-interface']],
            DryRun=True)
    except ec2.exceptions.ClientError as error:
        if error.response['Error']['Code'] != 'DryRunOperation':
            print(json.dumps({'launch_dry_run': error.response['Error']['Code'],
                              'message': error.response['Error']['Message'].split(
                                  'Encoded authorization failure message:')[0]}))
            return 1
    else:
        raise RuntimeError('Expected EC2 dry-run response')
    receipt = {'schema': 'jonesrec-scoped-session-activation-v1',
               'identity': expected, 'instance_count': counts[0],
               'managed_instance_count': counts[1], 'bucket_list_authorized': counts[2],
               'iam_inventory_denied': True, 'launch_dry_run': 'DryRunOperation',
               'instance_type': 'r8i.8xlarge', 'image_id': image_id,
               'instances_launched': False, 'objects_written': False}
    target = Path(__file__).with_name('verification.json')
    raw = json.dumps(receipt, indent=2) + '\n'
    if target.exists() and target.read_text() != raw:
        raise RuntimeError('Existing verification receipt differs')
    if not target.exists():
        target.write_text(raw)
    print(raw)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
