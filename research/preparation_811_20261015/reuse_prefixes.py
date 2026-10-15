"""Reuse certified order-preserving prefixes across the parallel-core family.

A prefix graph includes all processed vertices and a distinct stub for each
cut edge. A strictly increasing half-edge relabelling preserves the sorted
state iteration as well as the exact smoothing calculation and packed bounds.
Only tasks that have not begun evaluation receive imported checkpoints.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_packed as R
import prepare_shared as P
from skein_store import Store,digest
from prefix_census import mapping
from checkpoint_archives import read_store


def remap(states,ports):
    return {tuple((ports[a],ports[b],u,w) for a,b,u,w in key):poly for key,poly in states.items()}


def run(once=False):
    directory=ROOT/'out/preparation_811_packed';master=Store(directory/'family.sqlite')
    sources=P.source_identity()
    with master.connect() as db:
        candidates=[(task,json.loads(text)) for task,text in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON b.object_hash=o.hash WHERE b.kind='family'")]
    family,definition=next((f,d) for f,d in candidates if d['sources']==sources)
    rows={(r['diagram'],r['core_power']):r for r in definition['inputs']}
    task=lambda r:R.SCHEMA+'-'+digest({'spec':r['selected_spec'],'sources':sources})
    limits={}
    for name in ['left','right']:
        source=rows[name,25]['selected_spec']
        for power in range(25):
            target=rows[name,power]['selected_spec']
            limits[name,power]=[i for i in range(20,len(target['order']),20) if mapping(source,target,i) is not None]
    verified=set();imported=set()
    while True:
        if P.source_identity()!=sources:raise RuntimeError('sources changed')
        for name in ['left','right']:
            source_row=rows[name,25];source_task=task(source_row)
            source_path=directory/f'{name}_25.sqlite'
            if not source_path.exists():continue
            source_store=Store(source_path);available=set(map(int,source_store.slots(source_task,'packed_commit')))
            if not available:continue
            source_complete=source_store.get(source_task,'result',0) is not None
            # Validate the actual relocation against a fresh, independently
            # computed frontier on a different core power before any reuse.
            if name not in verified:
                witness_row=rows[name,18];witness_path=directory/f'{name}_18.sqlite'
                if not witness_path.exists() and not Path(str(witness_path)+'.gz').exists():continue
                witness_task=task(witness_row)
                with read_store(witness_path) as witness:
                    common=available & set(map(int,witness.slots(witness_task,'packed_commit'))) & set(limits[name,18])
                    if not common:continue
                    prior=master.get(family,'prefix_reuse_validation',name)
                    layer=prior['layer'] if prior is not None else max(common)
                    if layer not in common:raise ValueError('saved prefix witness is unavailable')
                    a=source_store.get(source_task,'packed_commit',layer);b=witness.get(witness_task,'packed_commit',layer)
                    ports=mapping(source_row['selected_spec'],witness_row['selected_spec'],layer)
                    assert remap(R.load(source_store,source_task,a),ports)==R.load(witness,witness_task,b)
                    for field in ['trace','peak_digit_capacity','packed_updates','template_updates','caps']:assert a[field]==b[field],field
                master.put(family,'prefix_reuse_validation',name,{'layer':layer,'source_task':source_task,
                    'witness_task':witness_task,'frontier_and_trace_equal':True})
                verified.add(name);print(json.dumps({'validated':name,'layer':layer}),flush=True)
            frontiers={}
            for power in range(25):
                if master.get(family,'slide',f'{name}:{power}') is not None:continue
                target_row=rows[name,power];target_task=task(target_row)
                possible=available & set(limits[name,power])
                if not possible:continue
                layer=max(possible)
                if (name,power,layer) in imported:continue
                target=Store(directory/f'{name}_{power:02d}.sqlite')
                with target.connect() as db:
                    events=db.execute("SELECT payload FROM skein_events WHERE task=? AND kind='preparation_attempt'",(target_task,)).fetchall()
                if any(json.loads(x[0])['event'] in ['started','resumed','completed'] for x in events):continue
                existing=list(map(int,target.slots(target_task,'packed_commit')))
                if existing and max(existing)>=layer:continue
                # Keep intermediate imports sparse: copying every source
                # checkpoint into every future slide duplicates large prefixes.
                # Always copy the best available prefix once the source finishes.
                terminal_prefix=layer==max(limits[name,power])
                if existing and layer-max(existing)<80 and not source_complete and not terminal_prefix:continue
                if layer not in frontiers:
                    commit=source_store.get(source_task,'packed_commit',layer)
                    frontiers[layer]=(commit,R.load(source_store,source_task,commit))
                commit,source_states=frontiers[layer]
                ports=mapping(source_row['selected_spec'],target_row['selected_spec'],layer)
                assert ports is not None
                states=remap(source_states,ports)
                proof={'schema':'monotone-marked-prefix-reuse-v1','source_task':source_task,
                       'source_commit_sha256':digest(commit),'source_spec_sha256':digest(source_row['selected_spec']),
                       'target_spec_sha256':digest(target_row['selected_spec']),'layer':layer,
                       'ports':sorted(ports.items()),'strictly_increasing':True}
                target.put(target_task,'prefix_reuse',layer,proof)
                metadata={k:commit[k] for k in ['trace','peak_digit_capacity','packed_updates','template_updates','caps']}
                R.save(target,target_task,layer,states,metadata)
                imported.add((name,power,layer));print(json.dumps({'imported':f'{name}:{power}','layer':layer}),flush=True)
        if once or len(master.slots(family,'slide'))==52:return
        time.sleep(10)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--once',action='store_true');run(p.parse_args().once)
