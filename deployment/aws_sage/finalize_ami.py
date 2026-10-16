"""Capture the already validated, stopped builder and verify launch authorization."""
import json,time
from pathlib import Path
from awscli.botocore.session import Session
from build_ami import OUT,ACCOUNT,REGION,write

def main():
    state=json.loads((OUT/'cloud_state.json').read_text());instance=state['instance']
    client=Session(profile='jonesrec').create_client('ec2',region_name=REGION)
    actual=client.describe_instances(InstanceIds=[instance])['Reservations'][0]['Instances'][0]
    assert actual['State']['Name']=='stopped'
    receipt=json.loads((OUT/'runtime_validation.json').read_text());assert receipt['Status']=='Success'
    name='jonesrec-sage-10-10-'+str(int(state['started']))
    if 'image' in state:image=state['image']
    else:
        existing=client.describe_images(Owners=['self'],Filters=[{'Name':'name','Values':[name]}])['Images']
        if existing:image=existing[0]['ImageId']
        else:
            tags=[{'Key':'Project','Value':'JonesRec'},{'Key':'Name','Value':name}]
            image=client.create_image(InstanceId=instance,Name=name,Description='Latest stable SageMath 10.10; current upstream exact ore_algebra, SnapPy 3.3.2, Docker. Optional numerical Cython extensions excluded.',NoReboot=False,TagSpecifications=[{'ResourceType':k,'Tags':tags} for k in ['image','snapshot']])['ImageId']
        state.update(image=image,stage='image_pending');write('cloud_state.json',state)
    print('AMI_CREATED',image,flush=True)
    while time.time()<state['deadline']:
        rec=client.describe_images(ImageIds=[image])['Images'][0]
        if rec['State']=='available':break
        if rec['State']=='failed':raise RuntimeError(str(rec.get('StateReason')))
        time.sleep(15)
    else:raise TimeoutError('AMI remains pending; builder stopped')
    assert rec['OwnerId']==ACCOUNT and not rec['Public']
    request=json.loads((OUT/'launch_request.json').read_text());request.update(ImageId=image,DryRun=True)
    try:client.run_instances(**request)
    except client.exceptions.ClientError as error:
        if error.response['Error']['Code']!='DryRunOperation':raise
    else:raise RuntimeError('expected dry run')
    write('ami.json',rec);state.update(stage='complete',custom_ami_launch_dry_run='DryRunOperation',finished=time.time());write('cloud_state.json',state)
    print('AMI_READY',image,'BUILDER_STOPPED',instance,flush=True)

if __name__=='__main__':main()
