"""EC2 host supervisor: preserve the dedicated EBS work volume and stop on exit."""
import hashlib,json,os,sqlite3,subprocess,sys,tarfile,time,traceback
from pathlib import Path
import boto3
from botocore.config import Config

ROOT=Path('/srv/jonesrec-benchmark')

def save(path,data):
    temp=path.with_suffix(path.suffix+'.tmp')
    with temp.open('w') as f:json.dump(data,f,sort_keys=True,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    temp.replace(path)

def main():
    config=json.loads(Path(sys.argv[1]).read_text());ROOT.mkdir(parents=True,exist_ok=True)
    output=ROOT/'results';output.mkdir(exist_ok=True);status={'state':'setup','deadline':config['deadline'],'started':time.time()}
    save(output/'host_status.json',status)
    s3=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=20,retries={'max_attempts':2}))
    process=None
    try:
        archive=ROOT/'source.tar.gz'
        if not archive.exists():s3.download_file(config['bucket'],config['input_key'],str(archive))
        if hashlib.sha256(archive.read_bytes()).hexdigest()!=config['input_sha256']:raise ValueError('bundle checksum mismatch')
        source=ROOT/'source'
        if not source.exists():
            source.mkdir()
            with tarfile.open(archive) as tar:tar.extractall(source,filter='data')
        manifest=json.loads((source/'bundle_manifest.json').read_text())
        for name,sha in manifest['files'].items():
            if hashlib.sha256((source/name).read_bytes()).hexdigest()!=sha:raise ValueError('source changed: '+name)
        identity=subprocess.check_output(['docker','run','--rm','--network','none',
            '--entrypoint','/bin/sh','jonesrec-sage:prepared','-c','id -u; id -g'],text=True).split()
        uid,gid=map(int,identity)
        os.chown(output,uid,gid)
        command=['docker','run','--name','jonesrec-benchmark','--cpus','32','--memory','232g','--memory-swap','232g','--pids-limit','4096','--network','none',
          '--mount',f'type=bind,src={source},dst=/work,readonly','--mount',f'type=bind,src={output},dst=/results','--workdir','/work',
          '-e','OPENBLAS_NUM_THREADS=1','-e','OMP_NUM_THREADS=1','-e','MKL_NUM_THREADS=1','-e','PYTHONDONTWRITEBYTECODE=1',
          'jonesrec-sage:prepared','-python','deployment/aws_sage/run_frozen_benchmark.py','--inputs','inputs/frozen_inputs.json.gz',
          '--directory','/results/computation','--workers','16']
        existing=subprocess.run(['docker','inspect','--format','{{.State.Running}}','jonesrec-benchmark'],capture_output=True,text=True)
        if existing.returncode==0:
            if existing.stdout.strip()=='true':raise RuntimeError('benchmark container is already running')
            subprocess.run(['docker','rm','jonesrec-benchmark'],check=True)
        status.update(state='running',command=command,computation_started=time.time());save(output/'host_status.json',status)
        with (output/'run.log').open('ab',buffering=0) as log:
            process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
            while process.poll() is None:
                if time.time()>=config['deadline']-90:
                    status['deadline_reached']=True
                    subprocess.run(['docker','stop','--time','30','jonesrec-benchmark'],timeout=45,check=False)
                    break
                with (output/'resources.jsonl').open('a') as f:
                    sample=subprocess.run(['docker','stats','--no-stream','--format','{{json .}}','jonesrec-benchmark'],capture_output=True,text=True,timeout=10)
                    f.write(json.dumps({'epoch':time.time(),'stats':sample.stdout.strip()})+'\n')
                time.sleep(5)
            code=process.wait(timeout=40)
        status.update(state='complete' if code==0 else 'interrupted',returncode=code,computation_finished=time.time())
    except BaseException as error:
        status.update(state='failed',error=repr(error),traceback=traceback.format_exc())
        if process is not None and process.poll() is None:
            subprocess.run(['docker','stop','--time','20','jonesrec-benchmark'],timeout=35,check=False)
    finally:
        save(output/'host_status.json',status)
        try:
            # Keep stage timings retrievable without downloading every checkpoint.
            summary_path=output/'computation'/'summary.json'
            if summary_path.exists():
                summary=json.loads(summary_path.read_text())
                fields=('knot','U_V_complete','annihilation_certified','residual',
                    'Hhat_route_started','resumed_attempt','total_attempt_seconds','stages')
                status['benchmark_results']=[{k:r[k] for k in fields} for r in summary['results']]
                save(output/'host_status.json',status)
            # No database writers remain. Checkpoint WAL before archiving.
            for path in output.rglob('*.sqlite'):
                with sqlite3.connect(path) as db:db.execute('PRAGMA wal_checkpoint(TRUNCATE)')
            result_archive=ROOT/'results.tar.gz'
            with tarfile.open(result_archive,'w:gz') as tar:tar.add(output,arcname='results')
            s3.upload_file(str(result_archive),config['bucket'],config['output_key'],ExtraArgs={'ServerSideEncryption':'AES256'})
            status.update(backup='uploaded',output_key=config['output_key'],archive_sha256=hashlib.sha256(result_archive.read_bytes()).hexdigest())
            save(output/'host_status.json',status)
            s3.put_object(Bucket=config['bucket'],Key=config['status_key'],Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
        except BaseException as error:
            status.update(backup='failed',backup_error=repr(error));save(output/'host_status.json',status)
        subprocess.run(['sync'],check=False)
        subprocess.run(['shutdown','-h','now'],check=False)

if __name__=='__main__':main()
