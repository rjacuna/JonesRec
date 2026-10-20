"""Launch one bounded r8a run only after both immutable input uploads finish."""
import json,subprocess,time,uuid,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent

def aws(*args):
 result=subprocess.run(['aws','--profile','jonesrec','--region','us-west-2',*args],text=True,capture_output=True)
 if result.returncode:raise RuntimeError(result.stderr)
 return json.loads(result.stdout) if result.stdout.strip() else None

def main():
 config=json.loads((HERE/'config.json').read_text())
 if (HERE/'cloud_receipt.json').exists():raise RuntimeError('recorded instance already exists; do not duplicate')
 for name in ('checkpoint.tar','project-runtime-v3.tar.gz'):
  head=aws('s3api','head-object','--bucket',config['bucket'],'--key',config['prefix']+'/'+name)
  if head['ContentLength']!=(HERE/('project.tar.gz' if name=='project-runtime-v3.tar.gz' else name)).stat().st_size:raise ValueError('uploaded input size mismatch')
 config['started_unix']=time.time();config['deadline']=int(config['started_unix'])+7200
 config['setup_deadline']=config['deadline'];config['computation_seconds']=7200
 config['project_key']=config['prefix']+'/project-runtime-v3.tar.gz'
 (HERE/'config.json').write_text(json.dumps(config,indent=2))
 encoded=json.dumps(config,sort_keys=True)
 script='''#!/bin/bash
set -euo pipefail
exec >> /var/log/jonesrec-symbolic-bootstrap.log 2>&1
DEADLINE=DEADLINE_VALUE
remaining=$((DEADLINE-$(date +%s)-5))
[ "$remaining" -gt 0 ] || { shutdown -h now; exit 1; }
shutdown -c || true
systemd-run --unit=jonesrec-budget-stop --on-active="${remaining}s" /sbin/shutdown -h now
trap 'sync; shutdown -h now' ERR
export DEBIAN_FRONTEND=noninteractive
if ! /usr/bin/python3 -c 'import boto3'; then apt-get update; apt-get install -y python3-boto3; fi
systemctl start docker
for n in $(seq 1 40); do
  dev=$(lsblk -dnbo NAME,SIZE | awk '$2==274877906944 {print "/dev/"$1;exit}')
  [ -n "$dev" ] && break
  sleep 2
done
[ -n "$dev" ]
if blkid "$dev"; then echo 'Refusing to format nonempty data disk'; exit 1; fi
mkfs.ext4 -F "$dev"
mkdir -p /srv/jonesrec-symbolic
mount "$dev" /srv/jonesrec-symbolic
uuid=$(blkid -s UUID -o value "$dev")
echo "UUID=$uuid /srv/jonesrec-symbolic ext4 defaults,nofail 0 2" >> /etc/fstab
cat > /srv/jonesrec-symbolic/config.json <<'CONFIG'
CONFIG_VALUE
CONFIG
/usr/bin/python3 - <<'PYCODE'
import boto3,json,hashlib,tarfile
from pathlib import Path
root=Path('/srv/jonesrec-symbolic');c=json.loads((root/'config.json').read_text())
s=boto3.client('s3',region_name='us-west-2');p=root/'project.tar.gz'
s.download_file(c['bucket'],c['project_key'],str(p))
with p.open('rb') as f:actual=hashlib.file_digest(f,'sha256').hexdigest()
if actual!=c['project_sha256']:raise ValueError('project archive checksum mismatch')
project=root/'project';project.mkdir()
with tarfile.open(p) as t:t.extractall(project,filter='data')
PYCODE
cat > /etc/systemd/system/jonesrec-symbolic.service <<'SERVICE'
[Unit]
After=docker.service network-online.target
Requires=docker.service
[Service]
Type=simple
ExecStart=/usr/bin/python3 /srv/jonesrec-symbolic/project/cloud/host.py
Restart=no
TimeoutStopSec=30
StandardOutput=append:/srv/jonesrec-symbolic/host.log
StandardError=append:/srv/jonesrec-symbolic/host.log
SERVICE
systemctl daemon-reload
systemctl start jonesrec-symbolic.service
'''.replace('DEADLINE_VALUE',str(config['deadline'])).replace('CONFIG_VALUE',encoded)
 (HERE/'user-data.sh').write_text(script)
 request={'ImageId':config['ami'],'InstanceType':'r8a.8xlarge','MinCount':1,'MaxCount':1,
   'ClientToken':'jonesrec-symbolic-811-'+str(uuid.uuid4()),'SubnetId':'subnet-ca3fc9bd',
   'SecurityGroupIds':['sg-026cec028505e1249'],'IamInstanceProfile':{'Name':'JonesRecCompute'},
   'MetadataOptions':{'HttpTokens':'required','HttpEndpoint':'enabled','HttpPutResponseHopLimit':2},
   'InstanceInitiatedShutdownBehavior':'stop',
   'BlockDeviceMappings':[{'DeviceName':'/dev/sda1','Ebs':{'VolumeType':'gp3','VolumeSize':64,'Encrypted':True,'DeleteOnTermination':True}},
       {'DeviceName':'/dev/sdf','Ebs':{'VolumeType':'gp3','VolumeSize':256,'Encrypted':True,'Iops':6000,'Throughput':500,'DeleteOnTermination':False}}],
   'TagSpecifications':[{'ResourceType':kind,'Tags':[{'Key':'Project','Value':'JonesRec'},{'Key':'Purpose','Value':'symbolic-811-two-hour'},{'Key':'Name','Value':'JonesRec-symbolic-811-r8a-20261018'}]} for kind in ('instance','volume','network-interface')]}
 (HERE/'launch_request.json').write_text(json.dumps(request,indent=2))
 result=aws('ec2','run-instances','--cli-input-json','file://'+str(HERE/'launch_request.json'),'--user-data','file://'+str(HERE/'user-data.sh'))
 instance=result['Instances'][0]
 receipt={'instance':instance['InstanceId'],'region':'us-west-2','type':instance['InstanceType'],
          'setup_deadline':config['setup_deadline'],'computation_seconds':7200,'start':config['started_unix'],'prefix':config['prefix'],'bucket':config['bucket'],
          'state':instance['State']['Name'],'config':str(HERE/'config.json'),'checkpoint':324,'budget':'7200 seconds from first restored checkpoint, setup and verified backup excluded','cleanup':'delete volumes and terminate only after verified S3 restoration'}
 (HERE/'cloud_receipt.json').write_text(json.dumps(receipt,indent=2));print(json.dumps(receipt),flush=True)

if __name__=='__main__':main()
