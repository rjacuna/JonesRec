"""Build one private Sage Docker AMI; no knot benchmark or certification."""
import base64,datetime,hashlib,json,sys,time
from pathlib import Path
from awscli.botocore.session import Session
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
OUT=ROOT/'out/aws_ami_build'
ACCOUNT='037997917226';REGION='us-west-2';BASE='ami-03d70b8354a16a8bc'

def write(name,value):
    p=OUT/name;tmp=p.with_suffix(p.suffix+'.tmp');tmp.write_text(json.dumps(value,sort_keys=True,indent=2,default=str)+'\n');tmp.replace(p)

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    s=Session(profile='jonesrec');ec2=s.create_client('ec2',region_name=REGION);ssm=s.create_client('ssm',region_name=REGION)
    arn=s.create_client('sts',region_name=REGION).get_caller_identity()['Arn']
    assert arn==f'arn:aws:sts::{ACCOUNT}:assumed-role/JonesRecOperator/jonesrec-local'
    state_path=OUT/'cloud_state.json'
    if state_path.exists():raise RuntimeError('A cloud build already exists. Inspect its saved state before resuming or launching anything else.')
    ore=json.loads((OUT/'ore-upstream.json').read_text());commit=ore['commit'];digest=ore['archive_sha256']
    files={'Dockerfile':(HERE/'Dockerfile').read_bytes(),'validate_environment.py':(HERE/'validate_environment.py').read_bytes(),'install_exact_ore.py':(HERE/'install_exact_ore.py').read_bytes()}
    script='''#!/bin/bash
set -euo pipefail
exec > >(tee /var/log/jonesrec-image-build.log) 2>&1
shutdown -P +110
trap 'echo failed > /var/lib/jonesrec-image-status' ERR
export DEBIAN_FRONTEND=noninteractive
apt-get update
apt-get install -y docker.io curl
systemctl enable --now docker
mkdir -p /opt/jonesrec-image
cd /opt/jonesrec-image
'''
    for name,data in files.items():script+=f"printf '%s' '{base64.b64encode(data).decode()}' | base64 -d > {name}\n"
    script+=f"curl --fail --location --retry 3 'https://codeload.github.com/mkauers/ore_algebra/tar.gz/{commit}' -o ore_algebra.tar.gz\necho '{digest}  ore_algebra.tar.gz' | sha256sum --check -\n"
    script+='''timeout 90m docker build -t jonesrec-sage:prepared .
docker run --rm --network none jonesrec-sage:prepared > /opt/jonesrec-image/runtime.json
docker image inspect jonesrec-sage:prepared > /opt/jonesrec-image/image-inspect.json
echo complete > /var/lib/jonesrec-image-status
'''
    (OUT/'user-data.sh').write_text(script)
    request={'ImageId':BASE,'InstanceType':'r8i.4xlarge','MinCount':1,'MaxCount':1,
      'SubnetId':'subnet-ca3fc9bd','SecurityGroupIds':['sg-026cec028505e1249'],
      'IamInstanceProfile':{'Name':'JonesRecCompute'},'MetadataOptions':{'HttpTokens':'required','HttpEndpoint':'enabled','HttpPutResponseHopLimit':2},
      'InstanceInitiatedShutdownBehavior':'stop','UserData':script,
      'BlockDeviceMappings':[{'DeviceName':'/dev/sda1','Ebs':{'VolumeType':'gp3','VolumeSize':64,'Iops':3000,'Throughput':125,'Encrypted':True,'DeleteOnTermination':True}}],
      'TagSpecifications':[{'ResourceType':kind,'Tags':[{'Key':'Project','Value':'JonesRec'},{'Key':'Purpose','Value':'Sage-AMI-builder'}]} for kind in ['instance','volume','network-interface']]}
    write('launch_request.json',{k:v for k,v in request.items() if k!='UserData'})
    result=ec2.run_instances(**request);instance=result['Instances'][0]['InstanceId'];deadline=time.time()+7200
    state={'instance':instance,'region':REGION,'started':time.time(),'deadline':deadline,'stage':'building','identity':arn,'base_ami':BASE,'ore_commit':commit,'files':{k:hashlib.sha256(v).hexdigest() for k,v in files.items()}}
    write('cloud_state.json',state);print('BUILDER_LAUNCHED',instance,flush=True)
    try:
        last=None;command=None;last_log=0
        while time.time()<deadline:
            current=ec2.describe_instances(InstanceIds=[instance])['Reservations'][0]['Instances'][0]
            if current['State']['Name'] in ('terminated','shutting-down','stopped','stopping'):
                raise RuntimeError('Builder stopped before completion: '+str(current.get('StateReason',current['State'])))
            nodes=ssm.describe_instance_information(Filters=[{'Key':'InstanceIds','Values':[instance]}])['InstanceInformationList']
            if nodes and nodes[0]['PingStatus']=='Online':
                command=ssm.send_command(InstanceIds=[instance],DocumentName='AWS-RunShellScript',Parameters={'commands':['cat /var/lib/jonesrec-image-status 2>/dev/null || true; tail -n 3 /var/log/jonesrec-image-build.log 2>/dev/null || true'],'executionTimeout':['30']})['Command']['CommandId']
                for attempt in range(20):
                    try:check=ssm.get_command_invocation(CommandId=command,InstanceId=instance)
                    except ssm.exceptions.InvocationDoesNotExist:time.sleep(1);continue
                    if check['Status'] in ['Success','Failed','TimedOut','Cancelled']:break
                    time.sleep(1)
                text=check.get('StandardOutputContent','').strip()
                if text!=last or time.time()-last_log>45:print('BUILD_PROGRESS',text,flush=True);last=text;last_log=time.time()
                if text.startswith('failed'):raise RuntimeError('guest image build failed')
                if text.startswith('complete'):break
            elif time.time()-last_log>45:print('WAITING_FOR_SSM',instance,flush=True);last_log=time.time()
            time.sleep(15)
        else:raise TimeoutError('two-hour build deadline reached')
        command=ssm.send_command(InstanceIds=[instance],DocumentName='AWS-RunShellScript',Parameters={'commands':['set -e; cat /opt/jonesrec-image/runtime.json; docker image inspect jonesrec-sage:prepared --format "{{.Id}}"; cloud-init clean --logs --machine-id; rm -f /etc/ssh/ssh_host_*'],'executionTimeout':['30']})['Command']['CommandId']
        time.sleep(2)
        check=ssm.get_command_invocation(CommandId=command,InstanceId=instance)
        write('runtime_validation.json',check)
        if check['Status']!='Success':raise RuntimeError('runtime receipt retrieval did not finish')
        state['stage']='stopping_for_image';write('cloud_state.json',state)
        ec2.stop_instances(InstanceIds=[instance])
        while time.time()<deadline:
            status=ec2.describe_instances(InstanceIds=[instance])['Reservations'][0]['Instances'][0]['State']['Name']
            if status=='stopped':break
            time.sleep(10)
        else:raise TimeoutError('deadline reached before builder stopped')
        name='jonesrec-sage-10-10-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
        tags=[{'Key':'Project','Value':'JonesRec'},{'Key':'Name','Value':name}]
        image=ec2.create_image(InstanceId=instance,Name=name,Description='SageMath 10.10, current ore_algebra, SnapPy in Docker; validated environment; no jobs autostart',NoReboot=False,TagSpecifications=[{'ResourceType':k,'Tags':tags} for k in ['image','snapshot']])['ImageId']
        state.update(stage='image_pending',image=image);write('cloud_state.json',state);print('AMI_CREATED',image,flush=True)
        while time.time()<deadline:
            rec=ec2.describe_images(ImageIds=[image])['Images'][0]
            if rec['State']=='available':break
            if rec['State']=='failed':raise RuntimeError(str(rec.get('StateReason')))
            time.sleep(15)
        else:raise TimeoutError('image still pending at deadline; builder is stopped')
        assert rec['OwnerId']==ACCOUNT and not rec['Public']
        dry=dict(request);dry.pop('UserData');dry['ImageId']=image;dry['DryRun']=True
        try:ec2.run_instances(**dry)
        except ec2.exceptions.ClientError as e:
            if e.response['Error']['Code']!='DryRunOperation':raise
        else:raise RuntimeError('expected dry-run response')
        state.update(stage='complete',image_state='available',custom_ami_launch_dry_run='DryRunOperation',finished=time.time());write('cloud_state.json',state)
        write('ami.json',rec);print('AMI_READY',image,'BUILDER_STOPPED',instance,flush=True)
    except BaseException as e:
        state.update(error=str(e),stage='interrupted');write('cloud_state.json',state);raise
    finally:
        current=ec2.describe_instances(InstanceIds=[instance])['Reservations'][0]['Instances'][0]['State']['Name']
        if current not in ('terminated','shutting-down'):
            ec2.stop_instances(InstanceIds=[instance])
        print('BUILDER_FINISHED_STATE',instance,current,flush=True)

if __name__=='__main__':main()
