"""Compact read-only progress for the current slide family."""
import json,sqlite3,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import digest
H=Path(__file__).resolve().parent;family=json.loads((H/'byte_decoder_migration.json').read_text())['new_family'];D=ROOT/'out/preparation_811_packed'
with sqlite3.connect((D/'family.sqlite').resolve().as_uri()+'?mode=ro',uri=True) as db:
    definition=json.loads(db.execute("SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind='family'",(family,)).fetchone()[0])
    done={r[0] for r in db.execute("SELECT slot FROM skein_bindings WHERE task=? AND kind='slide'",(family,))}
active=[]
for row in definition['inputs']:
    name=row['diagram'];power=row['core_power'];label=f'{name}:{power}'
    if label in done:continue
    task='packed-shared-preparation-v1-'+digest({'spec':row['selected_spec'],'sources':definition['sources']})
    log=D/f'{name}_{power:02d}.log'
    if not log.exists():continue
    events=[]
    for line in log.read_text().splitlines():
        try:e=json.loads(line)
        except json.JSONDecodeError:continue
        if e.get('work_task')==task:events.append(e)
    if events:
        last=events[-1];active.append({'slide':label,'layer':last['layer'],'crossings':len(row['selected_spec']['order']),'event':last['event']})
print(json.dumps({'completed':len(done),'required':52,'active':active}))
