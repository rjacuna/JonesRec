"""Read-only Linux topology/container counters for the next authorized run."""
import argparse,json,os,platform,subprocess,sys,time
from pathlib import Path


def text(path):
    try:return Path(path).read_text().strip()
    except OSError:return None


def probe():
    result={'schema':'jonesrec-runtime-probe-v1','epoch':time.time(),
        'platform':platform.platform(),'python':sys.version,'executable':sys.executable,
        'affinity':sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None}
    root=Path('/sys/devices/system/cpu')
    result['thread_siblings']={p.parent.parent.name:text(p) for p in root.glob('cpu[0-9]*/topology/thread_siblings_list')}
    result['numa_nodes']={p.parent.name:text(p) for p in Path('/sys/devices/system/node').glob('node[0-9]*/cpulist')}
    result['cgroup']={name:text('/sys/fs/cgroup/'+name) for name in
        ['cpu.max','cpu.stat','cpuset.cpus.effective','memory.max','memory.current','memory.peak','memory.events','io.stat']}
    result['process_cgroup']=text('/proc/self/cgroup')
    try:result['lscpu']=json.loads(subprocess.check_output(['lscpu','--json'],text=True,timeout=5))
    except (OSError,subprocess.SubprocessError,json.JSONDecodeError):result['lscpu']=None
    try:
        import sage.version
        result['sage']=sage.version.version
        import gmpy2
        result['gmp']=gmpy2.mp_version()
    except ImportError:pass
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path)
    a=p.parse_args();raw=json.dumps(probe(),indent=2)+'\n'
    if a.output:
        with a.output.open('x') as f:f.write(raw)
    else:print(raw,end='')

if __name__=='__main__':main()
