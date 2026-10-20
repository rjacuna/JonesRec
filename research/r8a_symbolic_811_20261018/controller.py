"""Wait for upload, launch once, then verify S3 restoration before EBS cleanup."""
import json,subprocess,time,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
BASE=['aws','--profile','jonesrec','--region','us-west-2']

def save(name,value):
 p=HERE/name;tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(value,indent=2));tmp.replace(p)

def aws(*args,allow_missing=False):
 r=subprocess.run(BASE+list(args),capture_output=True,text=True)
 if r.returncode:
  if allow_missing and any(x in r.stderr for x in ('404','NoSuchKey','Not Found','NotFound','InvalidVolume.NotFound')):return None
  raise RuntimeError(r.stderr)
 return json.loads(r.stdout) if r.stdout.strip() else {}

def get(c,key,name):
 path=HERE/name
 r=aws('s3api','get-object','--bucket',c['bucket'],'--key',c['prefix']+'/'+key,str(path),allow_missing=True)
 return json.loads(path.read_text()) if r is not None else None

def cleanup(r,proof):
 instance=r['instance'];c=json.loads((HERE/'config.json').read_text())
 manifest_key=proof['manifest_key'];file=HERE/'verified_remote_manifest.json'
 aws('s3api','get-object','--bucket',c['bucket'],'--key',manifest_key,str(file))
 if hashlib.sha256(file.read_bytes()).hexdigest()!=proof['manifest_sha256']:raise ValueError('cleanup manifest checksum mismatch')
 manifest=json.loads(file.read_text());names={x['path'] for x in manifest['files']}
 if not {'run/checkpoints/identity.json','run/checkpoints/U-left.head.json'}<=names:raise ValueError('checkpoint absent from verified backup')
 if not proof['checkpoint_validation']['all_checkpoint_payload_hashes_verified']:raise ValueError('checkpoint restore verification absent')
 save('restoration_verified.json',proof)
 entry=aws('ec2','describe-instances','--instance-ids',instance)['Reservations'][0]['Instances'][0]
 volumes=[m['Ebs']['VolumeId'] for m in entry['BlockDeviceMappings']]
 save('cleanup_plan.json',{'instance':instance,'volumes':volumes,'verified_manifest':manifest_key,'proof':proof})
 if entry['State']['Name'] not in ('stopped','stopping'):aws('ec2','stop-instances','--instance-ids',instance)
 subprocess.run(BASE+['ec2','wait','instance-stopped','--instance-ids',instance],check=True)
 deleted=[]
 for volume in volumes:
  aws('ec2','detach-volume','--volume-id',volume,'--instance-id',instance)
  subprocess.run(BASE+['ec2','wait','volume-available','--volume-ids',volume],check=True)
  aws('ec2','delete-volume','--volume-id',volume)
  for _ in range(30):
   if aws('ec2','describe-volumes','--volume-ids',volume,allow_missing=True) is None:break
   time.sleep(2)
  else:raise RuntimeError('volume deletion not confirmed')
  deleted.append(volume);save('volumes_deleted.json',{'deleted':deleted,'proof_sha256':proof['manifest_sha256']})
 aws('ec2','terminate-instances','--instance-ids',instance)
 subprocess.run(BASE+['ec2','wait','instance-terminated','--instance-ids',instance],check=True)
 save('cleanup_complete.json',{'instance':instance,'state':'terminated','deleted_volumes':deleted,
      'manifest_key':manifest_key,'manifest_sha256':proof['manifest_sha256'],'restoration_verified':True,'finished_unix':time.time()})

def main():
 try:
  c=json.loads((HERE/'config.json').read_text());upload_deadline=time.time()+7200
  while not (HERE/'cloud_receipt.json').exists():
   ready=aws('s3api','head-object','--bucket',c['bucket'],'--key',c['prefix']+'/checkpoint.tar',allow_missing=True)
   if ready and ready['ContentLength']==(HERE/'checkpoint.tar').stat().st_size:
    subprocess.run(['python3',str(HERE/'launch.py')],check=True);break
   if time.time()>upload_deadline:raise TimeoutError('checkpoint upload did not finish; nothing launched')
   save('controller_status.json',{'state':'waiting_for_upload','time':time.time()});time.sleep(30)
  r=json.loads((HERE/'cloud_receipt.json').read_text());save('controller_status.json',{'state':'monitoring','instance':r['instance']})
  while True:
   status=get(c,'status.json','latest_status.json')
   proof=get(c,'restoration_verified.json','latest_verification.json')
   if proof is not None:
    cleanup(r,proof);save('controller_status.json',{'state':'complete','instance':r['instance']});return
   entry=aws('ec2','describe-instances','--instance-ids',r['instance'])['Reservations'][0]['Instances'][0]
   if entry['State']['Name'] in ('stopped','terminated'):
    save('controller_status.json',{'state':'attention_required','instance':r['instance'],'reason':'Stopped without verified S3 restoration; EBS retained','status':status});return
   save('controller_status.json',{'state':'monitoring','instance':r['instance'],'status':status,'time':time.time()})
   time.sleep(30)
 except BaseException as error:
  save('controller_error.json',{'error':repr(error),'time':time.time()});raise

if __name__=='__main__':main()
