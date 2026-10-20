"""Two computation hours, then a fully restored S3 backup before cleanup."""
import json,os,sys,time,hashlib,subprocess,tarfile,traceback,sqlite3
from pathlib import Path
import boto3
from botocore.config import Config
from boto3.s3.transfer import TransferConfig
ROOT=Path('/srv/jonesrec-symbolic');PROJECT=ROOT/'project'
sys.path.insert(0,str(PROJECT/'deployment/aws_sage'))
from checkpoint_export import export_generation,S3Objects,restore_files

def save(path,value):
 path=Path(path);tmp=path.with_suffix('.tmp')
 with tmp.open('w') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())
 os.replace(tmp,path)

def sha(path):
 with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def verify_checkpoint(root):
 command=['docker','run','--rm','--user','0','--memory','16g','--memory-swap','16g','--network','none',
    '--mount',f'type=bind,src={PROJECT},dst=/work,readonly','--mount',f'type=bind,src={ROOT},dst=/data',
    '--workdir','/work','jonesrec-sage:prepared','-python','cloud/checkpoints_verify.py',str(root)]
 result=subprocess.run(command,check=True,capture_output=True,text=True,timeout=900)
 return json.loads(result.stdout.strip().splitlines()[-1])

def main():
 config=json.loads((ROOT/'config.json').read_text());status={'state':'setup','started':time.time(),'computation_seconds':7200}
 client=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=30,retries={'total_max_attempts':3,'mode':'standard'},max_pool_connections=16))
 def publish():
  save(ROOT/'status.json',status)
  client.put_object(Bucket=config['bucket'],Key=config['prefix']+'/status.json',Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
 process=None;computation_deadline=None
 try:
  publish();archive=ROOT/'checkpoint.tar'
  client.download_file(config['bucket'],config['prefix']+'/checkpoint.tar',str(archive),Config=TransferConfig(max_concurrency=8,multipart_chunksize=64*2**20))
  if sha(archive)!=config['checkpoint']['sha256']:raise ValueError('checkpoint archive checksum mismatch')
  imported=ROOT/'import';imported.mkdir(exist_ok=True)
  with tarfile.open(archive) as tar:tar.extractall(imported,filter='data')
  run=ROOT/'run';run.mkdir(exist_ok=True)
  command=['docker','run','--name','jonesrec-symbolic-811','--user','0','--cpus','32','--memory','232g','--memory-swap','232g',
      '--pids-limit','8192','--network','none','--mount',f'type=bind,src={PROJECT},dst=/work,readonly',
      '--mount',f'type=bind,src={ROOT},dst=/data','--workdir','/work','-e','OPENBLAS_NUM_THREADS=1','-e','OMP_NUM_THREADS=1',
      '-e','MKL_NUM_THREADS=1','-e','PYTHONDONTWRITEBYTECODE=1','jonesrec-sage:prepared','-python','cloud/job.py']
  status.update(state='restoring',workers=32,command=command,restoration_started=time.time());publish()
  requested=None;last_publish=0
  with (run/'run.log').open('ab',buffering=0) as log:
   process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT)
   while process.poll() is None:
    now=time.time();marker=run/'computation_start.json'
    if computation_deadline is None and marker.exists():
     start=json.loads(marker.read_text());computation_deadline=start['deadline']
     status.update(state='running',started_computation=start['started_unix'],computation_deadline=computation_deadline)
     subprocess.run(['systemctl','stop','jonesrec-budget-stop.timer'],check=True)
     subprocess.run(['systemd-run','--unit=jonesrec-computation-stop','--on-active='+str(max(1,int(computation_deadline-now)))+'s',
        '/usr/bin/docker','kill','--signal=SIGTERM','jonesrec-symbolic-811'],check=True)
     subprocess.run(['systemd-run','--unit=jonesrec-final-safety-stop','--on-active='+str(max(1,int(computation_deadline+7200-now)))+'s',
        '/sbin/shutdown','-h','now'],check=True)
     publish()
    stats=subprocess.run(['docker','stats','--no-stream','--format','{{json .}}','jonesrec-symbolic-811'],capture_output=True,text=True,timeout=15)
    try:status['docker']=json.loads(stats.stdout)
    except ValueError:status['docker_error']=stats.stderr.strip()[-300:]
    expired=(computation_deadline is not None and now>=computation_deadline) or (computation_deadline is None and now>=config['setup_deadline']-300)
    if expired:
     if requested is None:requested=now;status.update(state='checkpoint_stopping',stop_requested=now)
     subprocess.run(['docker','kill','--signal=SIGTERM','jonesrec-symbolic-811'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=15)
     if now-requested>600:subprocess.run(['docker','kill','jonesrec-symbolic-811'],check=False,timeout=15)
    status['updated']=now;save(ROOT/'status.json',status)
    if now-last_publish>30:publish();last_publish=now
    time.sleep(5)
   code=process.wait();status.update(returncode=code,computation_finished=time.time(),state='completed' if code==0 else 'checkpointed' if code==75 else 'stopped_or_failed')
  publish()
 except BaseException as error:
  status.update(state='failed',error=repr(error),traceback=traceback.format_exc())
 finally:
  if process is not None and process.poll() is None:
   subprocess.run(['docker','stop','--time','120','jonesrec-symbolic-811'],timeout=140,check=False)
  subprocess.run(['sync'],check=True)
  try:
   if (ROOT/'run/checkpoints/identity.json').exists():
    status['checkpoint_validation']=verify_checkpoint(Path('/data/run'));status['backup']='exporting';publish()
    backup_deadline=time.time()+5400
    if computation_deadline is None:
     subprocess.run(['systemctl','stop','jonesrec-budget-stop.timer'],check=False)
     subprocess.run(['systemd-run','--unit=jonesrec-backup-safety-stop','--on-active=6000s','/sbin/shutdown','-h','now'],check=True)
    objects=S3Objects(client,config['bucket'],config['prefix']+'/backup')
    receipt=export_generation({'run':ROOT/'run','project':PROJECT},ROOT/'export',objects,deadline=backup_deadline,chunk_bytes=64*2**20)
    status['export']=receipt;status['backup']='restoration_verifying';publish()
    response=client.get_object(Bucket=config['bucket'],Key=config['prefix']+'/backup/'+receipt['manifest_key'])
    try:raw=response['Body'].read()
    finally:response['Body'].close()
    if hashlib.sha256(raw).hexdigest()!=receipt['manifest_sha256']:raise ValueError('remote manifest checksum mismatch')
    manifest=json.loads(raw);destination=ROOT/'restored-verification'
    restore_files(manifest,destination,objects.open)
    status['restored_checkpoint_validation']=verify_checkpoint(Path('/data/restored-verification/run'))
    for p in (destination/'run').rglob('*.sqlite'):
     with sqlite3.connect(p.as_uri()+'?mode=ro',uri=True) as db:
      if db.execute('PRAGMA quick_check').fetchone()[0]!='ok':raise ValueError('restored SQLite integrity failed')
    proof={'manifest_sha256':receipt['manifest_sha256'],'manifest_key':config['prefix']+'/backup/'+receipt['manifest_key'],
      'all_files_restored':len(manifest['files']),'restored_bytes':sum(f['bytes'] for f in manifest['files']),
      'checkpoint_validation':status['restored_checkpoint_validation'],'verified_unix':time.time()}
    client.put_object(Bucket=config['bucket'],Key=config['prefix']+'/restoration_verified.json',Body=json.dumps(proof).encode(),ServerSideEncryption='AES256')
    status.update(backup='verified',restoration_verified=True,verification_key=config['prefix']+'/restoration_verified.json')
   else:status.update(backup='not_created',restoration_verified=False)
   status['local_durable']=True;publish()
  except BaseException as error:
   status.update(backup='incomplete',backup_error=repr(error),local_durable=True);save(ROOT/'status.json',status)
   try:publish()
   except BaseException:pass
  subprocess.run(['sync'],check=True)
  subprocess.run(['shutdown','-h','now'],check=False)

if __name__=='__main__':main()
