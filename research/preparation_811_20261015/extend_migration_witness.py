"""Retain a common historical checkpoint for cross-power prefix validation."""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_shared as P
import prepare_packed as R
from skein_store import Store,digest
from prefix_census import mapping
D=ROOT/'out/preparation_811_packed';master=Store(D/'family.sqlite');sources=P.source_identity()
with master.connect() as db:
    families=[(t,json.loads(v)) for t,v in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='family'")]
f,definition=next((t,d) for t,d in families if d['sources']==sources)
rows={(r['diagram'],r['core_power']):r for r in definition['inputs']}
for name in ['left','right']:
    pair=[]
    for power in [25,18]:
        row=rows[name,power];task=R.SCHEMA+'-'+digest({'spec':row['selected_spec'],'sources':sources})
        store=Store(D/f'{name}_{power:02d}.sqlite');migration=store.get(task,'equivalent_source_migration',0)
        pair.append((store,task,migration))
    common=set(pair[0][0].slots(pair[0][2]['old_task'],'packed_commit')) & set(pair[1][0].slots(pair[1][2]['old_task'],'packed_commit'))
    compatible=[int(layer) for layer in common if mapping(rows[name,25]['selected_spec'],rows[name,18]['selected_spec'],int(layer)) is not None]
    if not compatible:raise ValueError('no compatible prefix witness')
    layer=max(compatible)
    for store,task,migration in pair:
        if str(layer) in store.slots(task,'packed_commit'):continue
        old=migration['old_task'];meta=store.get(old,'packed_commit',layer)
        for sha in meta['chunks']:
            with store.connect() as db:
                payload=db.execute('SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind=? AND b.slot=?',(old,'packed_piece',sha)).fetchone()[0]
            assert hashlib.sha256(payload.encode()).hexdigest()==sha
            store.transact([],_encoded=[(task,'packed_piece',sha,payload)])
        store.put(task,'packed_commit',layer,meta)
        store.put(task,'migration_checkpoint_extension',layer,migration)
    print(name,'common witness layer',layer,flush=True)
