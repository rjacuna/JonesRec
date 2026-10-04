"""Serial kernel checks with pinned resumable receipts; run under memory_guard."""
import argparse,hashlib,json,re,subprocess,signal
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    a=argparse.ArgumentParser();a.add_argument('--limit',type=int,default=12);a.add_argument('--manifest',type=Path);a.add_argument('--checks',type=Path);a=a.parse_args()
    if bool(a.manifest)!=bool(a.checks):raise ValueError('manifest and checks must be provided together')
    pause=[False];signal.signal(signal.SIGUSR1,lambda *_:pause.__setitem__(0,True))
    src=a.manifest or ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_all_lean_manifest.json';src=src.resolve();m=json.loads(src.read_text());out=(a.checks or src.parent/'saved_unit_phi0_all_checks').resolve();out.mkdir(exist_ok=True);done=0
    for i,r in enumerate(m['modules']):
        p=ROOT/r['source'];assert sha(p)==r['source_sha256']
        o=ROOT/'lean/.lake/build/lib/lean'/Path(*r['module'].split('.')).with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
        receipt=out/f'{i:03d}.json';log=out/f'{i:03d}.log'
        if receipt.exists():
            d=json.loads(receipt.read_text());assert d['module']==r['module'] and d['kernel_checked']
            for x in d['pins']:assert sha(ROOT/x['path'])==x['sha256']
            continue
        if log.exists():raise FileExistsError('preserve failed attempt before retry: '+str(log))
        with log.open('x') as f:code=subprocess.run(['lake','env','lean','-o',str(o),str(p)],cwd=ROOT/'lean',stdout=f,stderr=subprocess.STDOUT).returncode
        text=log.read_text();ax=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
        assert code==0 and 'sorryAx' not in text and (ax or 'does not depend on any axioms' in text),(r['module'],code,str(log))
        for group in ax:assert set(re.findall(r'[A-Za-z_.]+',group))<={'propext','Classical.choice','Quot.sound'}
        record={'module':r['module'],'kernel_checked':True,'standard_axioms_only':True,'pins':[{'path':str(x.relative_to(ROOT)),'sha256':sha(x)} for x in [p,o,log]],'actual_source_semantics':False}
        with receipt.open('x') as f:f.write(json.dumps(record,indent=2)+'\n')
        print('checked',i,r['module'],flush=True);done+=1
        if pause[0] or (a.limit is not None and done>=a.limit):
            print('Bounded batch complete; receipts retained',flush=True);return
    summary=out/'complete.json'
    with summary.open('x') as f:f.write(json.dumps({'modules':len(m['modules']),'literal_bindings':m.get('literal_bindings',m.get('alias_count',0)),'kernel_checked':True,'actual_source_semantics':False,'ann_all':False},indent=2)+'\n')
    print('Complete literal bindings',m.get('literal_bindings',m.get('alias_count',0)),flush=True)
if __name__=='__main__':main()
