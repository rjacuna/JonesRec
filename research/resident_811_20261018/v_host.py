"""Live repair supervisor: preflight backup, bounded run, verified cloud restore."""
import json,os,sys,time,hashlib,subprocess,traceback
from pathlib import Path
import boto3
from botocore.config import Config
ROOT=Path('/srv/jonesrec-symbolic');BASE=ROOT/'attempt2';PROJECT=BASE/'project';RUN=BASE/'run'
sys.path.insert(0,str(PROJECT/'deployment/aws_sage'))
from checkpoint_export import export_generation,S3Objects,restore_files,file_sha256

def save(path,value):
 path=Path(path);tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(value,sort_keys=True));os.replace(tmp,path)

def main():
 config=json.loads((BASE/'config.json').read_text())
 client=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=60,retries={'total_max_attempts':3,'mode':'standard'},max_pool_connections=16))
 state={'state':'setup','computation_seconds':7200,'restore_workers':32,'event_workers':32,'swap_gib':64,'started':time.time()}
 def publish():
  save(BASE/'status.json',state)
  client.put_object(Bucket=config['bucket'],Key=config['prefix']+'/status.json',Body=json.dumps(state).encode(),ServerSideEncryption='AES256')
 def validate(path):
  command=['docker','run','--rm','--user','0','--memory','8g','--network','none','--mount',f'type=bind,src={PROJECT},dst=/work,readonly','--mount',f'type=bind,src={ROOT},dst=/data','--workdir','/work','jonesrec-sage:prepared','-python','cloud/checkpoints_verify.py',str(path)]
  p=subprocess.run(command,capture_output=True,text=True,timeout=900,check=True)
  return json.loads(p.stdout.strip().splitlines()[-1])
 def backup(roots,tag):
  objects=S3Objects(client,config['bucket'],config['prefix']+'/'+tag)
  receipt=export_generation(roots,BASE/(tag+'-export'),objects,deadline=time.time()+5400,chunk_bytes=64*2**20)
  with objects.open(receipt['manifest_key']) as stream:raw=stream.read()
  if hashlib.sha256(raw).hexdigest()!=receipt['manifest_sha256']:raise ValueError('manifest checksum')
  manifest=json.loads(raw);destination=BASE/(tag+'-restored')
  restore_files(manifest,destination,objects.open)
  return objects,receipt,manifest,destination
 def validate_residents(path):
  command=['docker','run','--rm','--user','0','--memory','8g','--network','none','--mount',f'type=bind,src={PROJECT},dst=/work,readonly','--mount',f'type=bind,src={ROOT},dst=/data','--workdir','/work','jonesrec-sage:prepared','-python','/data/attempt2/run/resident-v-right/validate_residents.py',str(path)]
  result=subprocess.run(command,capture_output=True,text=True,timeout=1800,check=True)
  return json.loads(result.stdout.strip().splitlines()[-1])
 process=None;deadline=1792323438.7923777
 try:
  state.update(state='V_right_computing',computation_deadline=deadline);publish()
  command=['docker','run','--name','jonesrec-symbolic-811-resident-v-right','--user','0','--cpus','32','--memory','232g','--memory-swap','296g','--network','none','--pids-limit','8192','--mount',f'type=bind,src={PROJECT},dst=/work,readonly','--mount',f'type=bind,src={ROOT},dst=/data','--workdir','/work','-e','OPENBLAS_NUM_THREADS=1','-e','OMP_NUM_THREADS=1','-e','MKL_NUM_THREADS=1','-e','RESIDENT_CHECKPOINT_SECONDS=0','jonesrec-sage:prepared','-python','/data/attempt2/run/resident-v-right/v_right.py']
  with (RUN/'resident-v-right/run.log').open('ab',buffering=0) as log:
   process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT)
   try:code=process.wait(timeout=max(1,deadline-time.time()))
   except subprocess.TimeoutExpired:
    subprocess.run(['docker','kill','jonesrec-symbolic-811-resident-v-right'],check=False,timeout=30);code=process.wait(timeout=30)
   state.update(state='finalizing',V_right_container_returncode=code,computation_finished=time.time());publish()
 finally:
  if process and process.poll() is None:subprocess.run(['docker','stop','--time','10','jonesrec-symbolic-811-resident-v-right'],check=False,timeout=90)
  try:
   subprocess.run(['sync'],check=True)
   run=RUN if (RUN/'checkpoints/identity.json').exists() else ROOT/'run'
   state['checkpoint_validation']=validate(Path('/data')/run.relative_to(ROOT))
   if (run/'right-helper/checkpoints/identity.json').exists():state['helper_validation']=validate(Path('/data')/run.relative_to(ROOT)/'right-helper')
   state['resident_validation']=validate_residents(Path('/data/attempt2/run'))
   state.update(state='backing_up',backup='exporting');publish()
   if deadline is None:
    subprocess.run(['systemctl','stop','jonesrec-attempt2-setup-safety.timer'],check=False)
    subprocess.run(['systemd-run','--unit=jonesrec-v2-backup-safety','--on-active=7200s','/sbin/shutdown','-h','now'],check=True)
   _,receipt,manifest,destination=backup({'run':run,'project':PROJECT},'backup')
   state['restored_checkpoint_validation']=validate(Path('/data')/destination.relative_to(ROOT)/'run')
   if (destination/'run/right-helper/checkpoints/identity.json').exists():state['restored_helper_validation']=validate(Path('/data')/destination.relative_to(ROOT)/'run/right-helper')
   state['restored_resident_validation']=validate_residents(Path('/data')/destination.relative_to(ROOT)/'run')
   proof={'resident_validation':state['restored_resident_validation'],'manifest_sha256':receipt['manifest_sha256'],'manifest_key':config['prefix']+'/backup/'+receipt['manifest_key'],'all_files_restored':len(manifest['files']),
    'restored_bytes':sum(f['bytes'] for f in manifest['files']),'checkpoint_validation':state['restored_checkpoint_validation'],
    'helper_validation':state.get('restored_helper_validation'),'verified_unix':time.time()}
   save(BASE/'restoration_verified.json',proof)
   client.put_object(Bucket=config['bucket'],Key=config['prefix']+'/restoration_verified.json',Body=json.dumps(proof).encode(),ServerSideEncryption='AES256')
   state.update(state='backup_verified',backup='verified',restoration_verified=True,proof=proof)
  except BaseException as e:state.update(backup='incomplete',backup_error=repr(e),backup_traceback=traceback.format_exc())
  try:publish()
  finally:
   subprocess.run(['sync'],check=True);subprocess.run(['shutdown','-h','now'],check=False)
if __name__=='__main__':main()
