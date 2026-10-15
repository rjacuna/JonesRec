"""Independently check the imported prefixes actually used by completed slides."""
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store,digest
import prepare_packed as R
from prefix_census import mapping
from reuse_prefixes import remap
from matrix_inputs import load
from checkpoint_archives import read_store
_,provenance=load();directory=ROOT/'out/preparation_811_packed';records=[]
for label,dependency in provenance['dependencies'].items():
    name,power=label.split(':');task=dependency['task']
    with read_store(directory/f'{name}_{int(power):02d}.sqlite') as target:
        layers=list(map(int,target.slots(task,'prefix_reuse')))
        if not layers:continue
        with target.connect() as db:
            events=[json.loads(row[0]) for row in db.execute("SELECT payload FROM skein_events WHERE task=? AND kind='preparation_attempt'",(task,))]
        resumed=[e['layer'] for e in events if e['event']=='resumed']
        eligible=[layer for layer in layers if any(layer<=start for start in resumed)]
        if not eligible:continue
        layer=max(eligible);proof=target.get(task,'prefix_reuse',layer)
        source=Store(directory/f'{name}_25.sqlite');source_task=proof['source_task']
        a=source.get(source_task,'packed_commit',layer);b=target.get(task,'packed_commit',layer)
        assert digest(a)==proof['source_commit_sha256']
        source_spec=source.get(source_task,'input',0)['spec'];target_spec=target.get(task,'input',0)['spec']
        assert digest(source_spec)==proof['source_spec_sha256'] and digest(target_spec)==proof['target_spec_sha256']
        ports=mapping(source_spec,target_spec,layer)
        assert ports is not None and sorted(ports.items())==list(map(tuple,proof['ports']))
        assert remap(R.load(source,source_task,a),ports)==R.load(target,task,b)
        for key in ['trace','peak_digit_capacity','packed_updates','template_updates','caps']:assert a[key]==b[key]
        records.append({'diagram':name,'core_power':int(power),'layer':layer,
                        'packed_prefix_updates':a['packed_updates'],'template_prefix_updates':a['template_updates'],
                        'source_commit_sha256':digest(a),'relocated_frontier_and_trace_equal':True})
        print('VERIFIED',label,'prefix',layer,flush=True)
result={'complete':True,'reused_slide_prefixes':len(records),'records':records,'family':provenance['family']}
target=Path(__file__).resolve().parent/'prefix_verification.json'
if target.exists():
    if json.loads(target.read_text())!=result:raise ValueError('verification artifact conflict')
else:
    with target.open('x') as out:json.dump(result,out,indent=2)
