"""Read-only summary of the enhanced 8_11 certification attempt."""
import json,sqlite3
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
launch=json.loads((HERE/'launch.json').read_text());task=launch['task']
path=ROOT/'out/certification_811_20261015/family.sqlite'
with sqlite3.connect(path.resolve().as_uri()+'?mode=ro',uri=True) as db:
    facts=list(db.execute('SELECT kind,slot FROM skein_bindings WHERE task=?',(task,)))
print(json.dumps({'task':task,'prepared':[s for k,s in facts if k=='prepared'],
                  'reduced_columns':[s for k,s in facts if k=='column'],
                  'matrices':[s for k,s in facts if k=='matrix'],
                  'A_exported':(HERE/'A_certificate.json').exists(),
                  'Hhat_only':False},indent=2))
