"""Archive only powers whose work was complete before these workers started."""
import json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_shared as P
from skein_store import Store
from checkpoint_archives import compress_completed
D=ROOT/'out/preparation_811_packed';master=Store(D/'family.sqlite');sources=P.source_identity()
with master.connect() as db:
    definitions=[(t,json.loads(v)) for t,v in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON b.object_hash=o.hash WHERE b.kind='family'")]
family=next(t for t,d in definitions if d['sources']==sources)
records=[]
for power in range(15):
    for side in ['left','right']:
        binding=master.get(family,'slide',f'{side}:{power}')
        if binding is None:raise ValueError('cannot archive unfinished work')
        path=D/f'{side}_{power:02d}.sqlite'
        if path.exists():
            store=Store(path)
            if store.get(binding['task'],'result',0) is None:raise ValueError('missing completed result')
        meta=compress_completed(path);records.append({'diagram':side,'core_power':power,**meta})
        print(side,power,meta['bytes'],meta['compressed_bytes'],flush=True)
result={'family':family,'records':records};target=Path(__file__).resolve().parent/'archive_receipts.json'
if target.exists():
    if json.loads(target.read_text())!=result:raise ValueError('archive receipt conflict')
else:
    with target.open('x') as out:json.dump(result,out,indent=2)
