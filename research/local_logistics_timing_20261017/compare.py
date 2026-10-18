"""Matched local old/new latency and cold/warm batch measurements, no replay."""
import concurrent.futures,gzip,hashlib,io,json,os,subprocess,tarfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/local_logistics_timing_20261017'
SAGE='/opt/homebrew/bin/sage'
REVISIONS={'old':'6e3ca302','new':'4885b461'}
INPUTS=ROOT/'research/cloud_benchmark_20261016/frozen_inputs.json.gz'

def snapshot(label,rev):
    target=OUT/'sources'/label;target.mkdir(parents=True,exist_ok=False)
    names=subprocess.check_output(['git','ls-tree','-r','--name-only',rev],cwd=ROOT,text=True).splitlines()
    names=[n for n in names if n.startswith(('twobridge/','skein/','aj/','deployment/aws_sage/')) and n.endswith(('.py','.sage'))]
    archive=subprocess.check_output(['git','archive',rev,'--',*names],cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:tar.extractall(target,filter='data')
    return target

def certify(source,knot,directory,workers=4):
    command=[SAGE,'-python',str(source/'deployment/aws_sage/run_frozen_benchmark.py'),'--inputs',str(INPUTS),'--only',knot,'--workers',str(workers),'--directory',str(directory)]
    directory.mkdir(parents=True,exist_ok=False)
    started=time.perf_counter()
    with (directory/'process.log').open('w') as log:subprocess.run(command,stdout=log,stderr=subprocess.STDOUT,check=True)
    wall=time.perf_counter()-started
    result=json.loads((directory/knot/'result.json').read_text())
    assert result['annihilation_certified'] and result['U_V_complete'] and not result['independent_replay'] and not result['resumed_attempt']
    assert all(v=='0' for v in result['residual'])
    return {'knot':knot,'process_seconds':wall,'computation_seconds':result['total_attempt_seconds']}

def main():
    OUT.mkdir(parents=True,exist_ok=False)
    sources={k:snapshot(k,v) for k,v in REVISIONS.items()};records=[]
    def save():
        temporary=OUT/'records.json.tmp'
        with temporary.open('w') as f:
            f.write(json.dumps({'revisions':REVISIONS,'input_sha256':hashlib.sha256(INPUTS.read_bytes()).hexdigest(),'records':records},indent=2)+'\n');f.flush();os.fsync(f.fileno())
        temporary.replace(OUT/'records.json')
    for label in sources:certify(sources[label],'3_1',OUT/('warmup-'+label))
    for trial in range(3):
        for knot in ['5_2','6_1']:
            for label in (['old','new'] if trial%2==0 else ['new','old']):
                row={'kind':'single','trial':trial,'variant':label,**certify(sources[label],knot,OUT/f'single-{trial}-{knot}-{label}')}
                records.append(row);save();print(json.dumps(row),flush=True)
    knots=['3_1','4_1','5_2','6_1','5_2','6_1']
    for trial in range(3):
        modes=['old-cold','new-cold','new-warm'] if trial%2==0 else ['new-warm','new-cold','old-cold']
        for mode in modes:
            source=sources['old' if mode=='old-cold' else 'new'];folder=OUT/f'batch-{trial}-{mode}';folder.mkdir()
            jobs=[{'knot':k,'workers':4,'memory_bytes':2**30,'directory':str(folder/f'job-{i}'/k)} for i,k in enumerate(knots)]
            start=time.perf_counter()
            if mode.endswith('cold'):
                with concurrent.futures.ThreadPoolExecutor(2) as pool:
                    results=list(pool.map(lambda pair:certify(source,pair[1],folder/f'job-{pair[0]}'),enumerate(knots)))
                pids=[]
            else:
                spec={'inputs':str(INPUTS),'cores':10,'memory_bytes':4*2**30,'max_jobs':2,'jobs':jobs}
                manifest=folder/'manifest.json';manifest.write_text(json.dumps(spec))
                with (folder/'process.log').open('w') as log:
                    subprocess.run([SAGE,'-python',str(source/'deployment/aws_sage/warm_batch.py'),'--manifest',str(manifest),'--output',str(folder/'batch.json')],stdout=log,stderr=subprocess.STDOUT,check=True)
                data=json.loads((folder/'batch.json').read_text());results=[];pids=[]
                for r in data['results']:
                    result=r['result'];assert result['annihilation_certified'] and not result['independent_replay'] and not result['resumed_attempt']
                    assert all(v=='0' for v in result['residual'])
                    results.append({'knot':result['knot'],'computation_seconds':result['total_attempt_seconds']});pids.append(r['worker_pid'])
            row={'kind':'batch','trial':trial,'variant':mode,'wall_seconds':time.perf_counter()-start,'jobs':results,'pids':pids,'concurrent_jobs':2,'workers_per_job':4}
            records.append(row);save();print(json.dumps(row),flush=True)
if __name__=='__main__':main()
