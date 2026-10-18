"""EC2 host supervisor: preserve the dedicated EBS work volume and stop on exit."""
import json,math,os,subprocess,sys,tarfile,time,traceback
from pathlib import Path
import boto3
from botocore.config import Config
from checkpoint_export import file_sha256,export_generation,S3Objects,run_bounded

ROOT=Path('/srv/jonesrec-benchmark')

def save(path,data):
    temp=path.with_suffix(path.suffix+'.tmp')
    with temp.open('w') as f:json.dump(data,f,sort_keys=True,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    temp.replace(path)

def publish_backup(config,output,status):
    # A separate spawned process owns all network operations during finalization.
    s3=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=20,retries={'total_max_attempts':2,'mode':'standard'}))
    prefix=config['output_key']+'.chunks'
    receipt=export_generation({'results':Path(output)},ROOT/'export-manifests',
        S3Objects(s3,config['bucket'],prefix),deadline=config['deadline']-5,
        chunk_bytes=config.get('export_chunk_bytes',8*2**20))
    status.update(backup='uploaded',local_durable=True,remote_verified=True,export=receipt,output_key=prefix+'/'+receipt['manifest_key'])
    s3.put_object(Bucket=config['bucket'],Key=config['status_key'],Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
    return status


def main():
    config=json.loads(Path(sys.argv[1]).read_text());ROOT.mkdir(parents=True,exist_ok=True)
    output=ROOT/'results';output.mkdir(exist_ok=True);status={'state':'setup','deadline':config['deadline'],'started':time.time()}
    save(output/'host_status.json',status)
    s3=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=20,retries={'total_max_attempts':2,'mode':'standard'}))
    reserve=float(config.get('export_reserve_seconds',90))
    if not math.isfinite(reserve) or reserve<5:raise ValueError('export reserve must be finite and at least five seconds')
    if not math.isfinite(float(config['deadline'])):raise ValueError('finite deadline required')
    process=None
    try:
        archive=ROOT/'source.tar.gz'
        if not archive.exists():s3.download_file(config['bucket'],config['input_key'],str(archive))
        if file_sha256(archive)!=config['input_sha256']:raise ValueError('bundle checksum mismatch')
        source=ROOT/'source'
        if not source.exists():
            source.mkdir()
            with tarfile.open(archive) as tar:tar.extractall(source,filter='data')
        manifest=json.loads((source/'bundle_manifest.json').read_text())
        for name,sha in manifest['files'].items():
            if file_sha256(source/name)!=sha:raise ValueError('source changed: '+name)
        identity=subprocess.check_output(['docker','run','--rm','--network','none',
            '--entrypoint','/bin/sh','jonesrec-sage:prepared','-c','id -u; id -g'],text=True).split()
        uid,gid=map(int,identity)
        os.chown(output,uid,gid)
        if config.get('batch_manifest'):
            relative=Path(config['batch_manifest'])
            if relative.is_absolute() or '..' in relative.parts:raise ValueError('invalid batch manifest path')
            entry=['deployment/aws_sage/warm_batch.py','--manifest','/work/'+str(relative),'--output','/results/batch_result.json']
        else:
            entry=['deployment/aws_sage/run_frozen_benchmark.py','--inputs','inputs/frozen_inputs.json.gz',
                   '--directory','/results/computation','--workers','16']
        command=['docker','run','--name','jonesrec-benchmark','--cpus','32','--memory','232g','--memory-swap','232g','--pids-limit','4096','--network','none',
          '--mount',f'type=bind,src={source},dst=/work,readonly','--mount',f'type=bind,src={output},dst=/results','--workdir','/work',
          '-e','JONESREC_IPC_DIRECTORY=/results/.jonesrec-ipc','-e','OPENBLAS_NUM_THREADS=1','-e','OMP_NUM_THREADS=1','-e','MKL_NUM_THREADS=1','-e','PYTHONDONTWRITEBYTECODE=1',
          'jonesrec-sage:prepared','-python',*entry]
        existing=subprocess.run(['docker','inspect','--format','{{.State.Running}}','jonesrec-benchmark'],capture_output=True,text=True)
        if existing.returncode==0:
            if existing.stdout.strip()=='true':raise RuntimeError('benchmark container is already running')
            subprocess.run(['docker','rm','jonesrec-benchmark'],check=True)
        status.update(state='running',command=command,computation_started=time.time());save(output/'host_status.json',status)
        with (output/'run.log').open('ab',buffering=0) as log:
            process=subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
            while process.poll() is None:
                if time.time()>=config['deadline']-reserve:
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
            batch_path=output/'batch_result.json'
            if summary_path.exists() or batch_path.exists():
                summary=json.loads(summary_path.read_text()) if summary_path.exists() else {'results':[r['result'] for r in json.loads(batch_path.read_text())['results']]}
                fields=('knot','U_V_complete','annihilation_certified','residual',
                    'Hhat_route_started','resumed_attempt','total_attempt_seconds','stages')
                status['benchmark_results']=[{k:r[k] for k in fields} for r in summary['results']]
                save(output/'host_status.json',status)
            running=subprocess.run(['docker','inspect','--format','{{.State.Running}}','jonesrec-benchmark'],capture_output=True,text=True,timeout=10)
            if running.returncode and not any(x in running.stderr.lower() for x in ('no such object','no such container')):
                raise RuntimeError('cannot verify compute container stopped: '+running.stderr)
            if running.returncode==0 and running.stdout.strip()=='true':
                raise RuntimeError('refusing to export while compute container is running')
            status=run_bounded(publish_backup,(config,str(output),status),config['deadline']-5)
            save(output/'host_status.json',status)
        except BaseException as error:
            status.update(backup='failed',remote_verified=False,local_results_retained=str(output),backup_error=repr(error));save(output/'host_status.json',status)
        status['shutdown_requested']=True;save(output/'host_status.json',status)
        try:subprocess.run(['sync'],check=False,timeout=5)
        except subprocess.TimeoutExpired:
            status['sync_timeout']=True;save(output/'host_status.json',status)
        finally:subprocess.run(['shutdown','-h','now'],check=False)

if __name__=='__main__':main()
