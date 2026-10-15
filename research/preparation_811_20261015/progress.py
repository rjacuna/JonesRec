"""Compact read-only progress for the current slide family."""
import hashlib,json,sqlite3,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import digest
H=Path(__file__).resolve().parent;D=ROOT/'out/preparation_811_packed'
sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((ROOT/'twobridge').glob('*.py'))}
with sqlite3.connect((D/'family.sqlite').resolve().as_uri()+'?mode=ro',uri=True) as db:
    families=[(task,json.loads(payload)) for task,payload in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='family'")]
    current=[(task,value) for task,value in families if value['sources']==sources]
    if len(current)!=1:raise ValueError('no unique preparation family matches the current source; initialize the runner first')
    family,definition=current[0]
    done={r[0] for r in db.execute("SELECT slot FROM skein_bindings WHERE task=? AND kind='slide'",(family,))}
active=[]
for row in definition['inputs']:
    name=row['diagram'];power=row['core_power'];label=f'{name}:{power}'
    if label in done:continue
    task='packed-shared-preparation-v1-'+digest({'spec':row['selected_spec'],'sources':definition['sources']})
    log=D/f'{name}_{power:02d}.log'
    events=[]
    for line in (log.read_text().splitlines() if log.exists() else []):
        try:e=json.loads(line)
        except json.JSONDecodeError:continue
        if e.get('work_task')==task:events.append(e)
    if events:
        last=events[-1];active.append({'slide':label,'layer':last['layer'],'crossings':len(row['selected_spec']['order']),'event':last['event']})
    else:
        path=D/f'{name}_{power:02d}.sqlite'
        if path.exists():
            with sqlite3.connect(path.resolve().as_uri()+'?mode=ro',uri=True) as db:
                saved=db.execute("SELECT MAX(CAST(slot AS INTEGER)) FROM skein_bindings WHERE task=? AND kind='packed_commit'",(task,)).fetchone()[0]
            if saved is not None:
                active.append({'slide':label,'layer':saved,'crossings':len(row['selected_spec']['order']),'event':'saved_prefix'})
print(json.dumps({'completed':len(done),'required':52,'pending_with_progress':active}))
