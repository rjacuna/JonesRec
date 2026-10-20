"""Copy verified structural frontiers into a new, explicitly pinned successor store.

Used only for this control/memory-policy revision. Reads every old chunk through
its integrity checks; stores exact existing coefficients without any diagram step.
Both source trees remain preserved. Does not relabel an old store's identity.
"""
import sys,json,time,hashlib,os,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT))
import checkpoints as C
from resources import source_pin
from run import freeze_sources

def promote(source,destination):
    source=Path(source);destination=Path(destination);destination.mkdir(exist_ok=True)
    design=destination/'design.json';C.atomic(design,(source/'design.json').read_bytes())
    oldpin=json.loads((source/'checkpoints/identity.json').read_text())
    newpin=source_pin(ROOT/'run.py',[ROOT,ROOT.parents[1]/'twobridge'],[design])
    # Only the reviewed control/transport files changed during migration.
    allowed={'run.py','kernels.py','native_transport.py','test_runtime.py','validate_workflows.py','optimized.py'}
    old_sources=oldpin['sources'];new_sources=newpin['sources']
    for name,sha in old_sources.items():
        archived=source/'source'/(sha+'-'+Path(name).name)
        if hashlib.sha256(archived.read_bytes()).hexdigest()!=sha:raise ValueError('source archive mismatch')
    changed={Path(name).name for name in set(old_sources)|set(new_sources) if old_sources.get(name)!=new_sources.get(name)}
    if 'generic.py' in changed:
        old_path=next(name for name in old_sources if Path(name).name=='generic.py')
        archived=source/'source'/(old_sources[old_path]+'-generic.py')
        current=ROOT/'generic.py'
        clean=lambda data:'\n'.join(line.rstrip() for line in data.splitlines())
        if clean(archived.read_text())!=clean(current.read_text()):raise ValueError('generic mathematics changed')
        allowed.add('generic.py')
    if not changed<=allowed:raise ValueError('unreviewed source changes: '+str(changed-allowed))
    freeze_sources(newpin,destination/'source')
    with_store=C.Store(source/'checkpoints',oldpin)
    target=C.Store(destination/'checkpoints',newpin);phases=[]
    try:
        for path in sorted((source/'checkpoints').glob('*.head.json')):
            name=path.name[:-10];head=json.loads(path.read_text());row=dict(head['meta'])
            phases.append({'phase':name,'index':row['index'],'complete':row['complete']})
            row['migration_source_identity']=with_store.identity
            with_store._verify(head)
            for chunk in head['chunks']:
                src=source/'checkpoints'/chunk['file'];dst=destination/'checkpoints'/chunk['file']
                if not dst.exists():
                    try:os.link(src,dst)
                    except OSError:shutil.copy2(src,dst)
            head['identity']=target.identity;head['meta']=row
            head.pop('manifest_sha256',None)
            head['manifest_sha256']=hashlib.sha256(C.canonical(head)).hexdigest()
            target._verify(head)
            C.atomic(target._head(name),C.canonical(head))
            del row
        receipt={'kind':'verified-structural-republication','source_identity':with_store.identity,'target_identity':target.identity,'phases':phases,'diagram_events_executed':0,'source_retained':True,'changed_control_files':sorted(changed),'reason':'Memory admission and preferred CLI controls revised; coefficient and event mathematics unchanged.'}
        C.atomic(destination/'migration.json',C.canonical(receipt))
    finally:target.close();with_store.close()
    print('RESULTS '+str(destination),flush=True)

if __name__=='__main__':promote(sys.argv[1],sys.argv[2])
