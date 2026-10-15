"""Audit and export a completed family; optionally wait for all workers."""
import argparse,json,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_shared as P
from skein_store import Store


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--wait',action='store_true');args=parser.parse_args()
    store=Store(ROOT/'out/preparation_811_packed/family.sqlite');sources=P.source_identity()
    with store.connect() as db:
        definitions=[(t,json.loads(s)) for t,s in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON b.object_hash=o.hash WHERE b.kind='family'")]
    family=next(t for t,d in definitions if d['sources']==sources);last=None
    while True:
        count=len(store.slots(family,'slide'))
        if count!=last:print('COMPLETED',count,'/52',flush=True);last=count
        if count==52:break
        if not args.wait:raise ValueError('family incomplete')
        time.sleep(10)
    expected={f'{name}:{j}' for name in ['left','right'] for j in range(26)}
    if set(store.slots(family,'slide'))!=expected:raise ValueError('wrong slide coverage')
    store.put(family,'complete',0,{'slides':52,'annihilation_started':False})
    for name in ['verify_rows.py','verify_reused_prefixes.py','verify_migration.py']:
        print('RUN',name,flush=True);subprocess.run([sys.executable,str(HERE/name)],check=True,cwd=ROOT)
    subprocess.run([sys.executable,str(HERE/'status.py'),'--family',family,'--export',str(HERE/'results.json.gz')],check=True,cwd=ROOT,stdout=subprocess.DEVNULL)
    subprocess.run([sys.executable,str(HERE/'verify_bundle.py')],check=True,cwd=ROOT)
    for name in ['summarize.py','write_manifest.py']:
        subprocess.run([sys.executable,str(HERE/name)],check=True,cwd=ROOT)
    print('AUDITED AND EXPORTED',family,flush=True)

if __name__=='__main__':main()
