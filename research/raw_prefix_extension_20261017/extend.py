"""Install verified raw-prefix continuations while the coordinator is stopped.

Identical initial labels, event orientation, and event prefixes give identical
raw frontiers by induction over serial_step. No fused states or framing are
reused. Shared immutable chunks remain reachable from the target head.
"""
import copy, hashlib, json, sys
from pathlib import Path

def witness(design, half):
    def events(side):
        seq=design['designs'][side]['diagram']['instructions']
        cut=next(i for i,e in enumerate(seq) if e[0]=='block_loop')
        return seq[:cut] if half=='left' else list(reversed(seq[cut+1:]))
    source,target=events('U'),events('V')
    if not source or len(source)>=len(target) or target[:len(source)]!=source:
        raise ValueError('not a strict raw event prefix')
    return {'source':'U-'+half,'target':'V-'+half,'index':len(source),
            'target_events':len(target),'reverse':half=='right',
            'initial_boundary':'(a,a;2b)','prefix':source,'suffix':target[len(source):]}

def continuation(store, w):
    source=json.loads(store._head(w['source']).read_text());store._verify(source)
    if source['payload']!='states' or not source['meta']['complete'] or source['meta']['index']!=w['index']:
        raise ValueError('source is not the completed raw prefix')
    target=copy.deepcopy(source)
    target['meta']['complete']=False
    target['meta']['prefix_extension_witness']={**w,'source_manifest_sha256':source['manifest_sha256']}
    target.pop('manifest_sha256')
    target['manifest_sha256']=hashlib.sha256(__import__('checkpoints').canonical(target)).hexdigest()
    store._verify(target)
    return target

def install(code, run):
    sys.path.insert(0,str(code))
    import checkpoints as C
    from resources import source_pin
    design_path=run/'design.json';design=json.loads(design_path.read_text())
    pin=json.loads((run/'checkpoints/identity.json').read_text())
    if pin!=source_pin(code/'run.py',[code,code.parents[1]/'twobridge'],[design_path]):
        raise ValueError('source/runtime/input pin changed')
    # Exclusive Store lock rejects an active coordinator, even if SIGSTOPed.
    store=C.Store(run/'checkpoints',pin)
    try:
        prepared=[]
        for half in ('left','right'):
            w=witness(design,half);head=continuation(store,w)
            path=store._head(w['target'])
            if path.exists():
                old=json.loads(path.read_text());store._verify(old)
                if old['meta']['index']>w['index'] or old['meta'].get('complete'):
                    continue
            prepared.append((w,path,head))
        for w,path,head in prepared:
            C.atomic(path,C.canonical(head));store._verify(json.loads(path.read_text()))
        receipt={'source_identity':store.identity,'extensions':[{'source':w['source'],'target':w['target'],
            'index':w['index'],'target_events':w['target_events'],'suffix':w['suffix'],
            'rows':h['rows'],'manifest_sha256':h['manifest_sha256']} for w,p,h in prepared],
            'all_payload_hashes_verified':True,'raw_only':True}
        C.atomic(run/'prefix_extension_receipt.json',C.canonical(receipt));print(json.dumps(receipt),flush=True)
    finally:store.close()

if __name__=='__main__':install(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
