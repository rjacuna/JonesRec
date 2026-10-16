"""One bounded EC2 experiment session; persistent jobs, receipts, final backup."""
import hashlib,json,os,sqlite3,subprocess,sys,tarfile,time,traceback
from pathlib import Path
import boto3
from botocore.config import Config
ROOT=Path('/srv/jonesrec-benchmark/optimization_20261016')
DEADLINE=int(sys.argv[1]);BUCKET='jonesrec-037997917226-usw2';PREFIX='optimization/20261016/'

def save(path,value):
    path.parent.mkdir(parents=True,exist_ok=True);tmp=path.with_suffix('.tmp')
    with tmp.open('w') as f:json.dump(value,f,indent=2);f.flush();os.fsync(f.fileno())
    tmp.replace(path)

def main():
    ROOT.mkdir(exist_ok=True);(ROOT/'jobs').mkdir(exist_ok=True);(ROOT/'results').mkdir(exist_ok=True)
    s3=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=20,retries={'max_attempts':2}))
    status={'deadline':DEADLINE,'started':time.time(),'jobs':[],'state':'running'}
    try:
        while time.time()<DEADLINE-150 and not (ROOT/'finish').exists():
            pending=[p for p in sorted((ROOT/'jobs').glob('*.json')) if not (ROOT/'results'/p.stem/'receipt.json').exists()]
            if not pending:time.sleep(2);continue
            jobpath=pending[0];job=json.loads(jobpath.read_text());out=ROOT/'results'/jobpath.stem
            out.mkdir(exist_ok=True);os.chown(out,1001,1001)
            source=(ROOT/'sources'/job['source']).resolve()
            if source.parent!=ROOT/'sources' or not source.is_dir():raise ValueError('invalid source')
            args=job.get('args',[])
            entry=job.get('entry','research/aws_optimization_20261016/profile_run.py')
            cmd=['docker','run','--rm','--name','jonesrec-optimization','--cpus','32','--memory','232g','--memory-swap','232g','--network','none','--pids-limit','4096',
                '--mount',f'type=bind,src={source},dst=/work,readonly','--mount',f'type=bind,src={out},dst=/results','-w','/work',
                '-e','OPENBLAS_NUM_THREADS=1','-e','OMP_NUM_THREADS=1','-e','MKL_NUM_THREADS=1','-e','PYTHONDONTWRITEBYTECODE=1',
                'jonesrec-sage:prepared','-python',entry,*args]
            start=time.time();receipt={'job':job,'started':start,'command':cmd}
            save(out/'start.json',receipt);status['current']=jobpath.stem;save(ROOT/'status.json',status)
            with (out/'run.log').open('ab',buffering=0) as log:
                proc=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT)
                while proc.poll() is None:
                    if time.time()>DEADLINE-150:
                        subprocess.run(['docker','stop','-t','20','jonesrec-optimization'],timeout=30,check=False);break
                    time.sleep(1)
                rc=proc.wait(timeout=40)
            receipt.update(returncode=rc,finished=time.time(),wall_seconds=time.time()-start)
            files=list(out.glob('computation/*/result.json'))
            receipt['results']=[json.loads(p.read_text()) for p in files]
            profiles={}
            for p in out.glob('computation/profile-*.jsonl'):
                rows=[json.loads(x) for x in p.read_text().splitlines()];profiles[p.name]=rows[-1] if rows else None
            receipt['profiles']=profiles
            save(out/'receipt.json',receipt);status['jobs'].append(receipt);status.pop('current',None);save(ROOT/'status.json',status)
            s3.put_object(Bucket=BUCKET,Key=PREFIX+'status.json',Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
    except BaseException as e:status.update(error=repr(e),traceback=traceback.format_exc())
    finally:
        status['state']='finished';save(ROOT/'status.json',status)
        try:
            for p in (ROOT/'results').rglob('*.sqlite'):
                with sqlite3.connect(p) as db:db.execute('PRAGMA wal_checkpoint(TRUNCATE)')
            archive=ROOT/'results.tar.gz'
            with tarfile.open(archive,'w:gz') as t:
                t.add(ROOT/'results',arcname='results');t.add(ROOT/'sources',arcname='sources');t.add(ROOT/'jobs',arcname='jobs')
            s3.upload_file(str(archive),BUCKET,PREFIX+'results.tar.gz',ExtraArgs={'ServerSideEncryption':'AES256'})
            status.update(archive_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),archive_bytes=archive.stat().st_size,backup='uploaded')
            save(ROOT/'status.json',status);s3.put_object(Bucket=BUCKET,Key=PREFIX+'status.json',Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
        except BaseException as e:status['backup_error']=repr(e);save(ROOT/'status.json',status)
        subprocess.run(['sync']);subprocess.run(['shutdown','-h','now'])
if __name__=='__main__':main()
