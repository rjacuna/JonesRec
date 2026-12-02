"""Import an existing enhanced family, replaying saved moves without optimizing.

sage -python -m jonesrec.import_diagrams frozen_inputs.json.gz --database path.sqlite
"""
import argparse
from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path

from jonesrec.visualization._diagram_cache import ArtifactCache,enhancement_binding,family_binding


def _label_saved_components(spec,side,power):
    """Recover display roles only when this saved family's components identify them.

    Its basis rectangles have no self-crossings or mutual crossings and each
    winds once around both punctures. The unique self-crossing component is
    the peripheral curve. Ambiguous inputs are rejected rather than guessed.
    """
    result=deepcopy(spec)
    edges={(v,h):((u,k),(a,b)) for v,h,u,k,a,b in spec['edges']}
    if spec['loops']:raise ValueError('Import needs explicit crossing components for this family.')
    components=[];owner={}
    for start in edges:
        if start in owner:continue
        seen=set();pending=[start]
        while pending:
            h=pending.pop()
            if h in seen:continue
            seen.add(h);pending.extend([edges[h][0],(h[0],(h[1]+2)%4)])
        index=len(components);components.append(seen)
        owner.update({h:index for h in seen})
    if len(components)!=power+1:raise ValueError('Saved component count differs from the basis index.')
    self_crossings=[sum(owner[v,0]==i==owner[v,1] for v in spec['order']) for i in range(len(components))]
    candidates=[i for i,c in enumerate(self_crossings) if c]
    if power==0:candidates=[0]
    if len(candidates)!=1:raise ValueError('Cannot uniquely identify the saved peripheral component.')
    peripheral=candidates[0]
    for i,ports in enumerate(components):
        if i==peripheral:continue
        start=min(ports);h=start;w=[0,0];seen=set()
        while h not in seen:
            seen.add(h);dest,weight=edges[h]
            w=[w[j]+weight[j] for j in range(2)]
            h=(dest[0],(dest[1]+2)%4)
        if h!=start or list(map(abs,w))!=[1,1]:
            raise ValueError('Saved basis component does not wind once around both punctures.')
    for v in spec['order']:
        a,b=owner[v,0],owner[v,1]
        if a!=peripheral and b!=peripheral:raise ValueError('Unexpected crossing between basis components.')
    result['component_roles']=[[v,h,side if owner[v,h]==peripheral else 'basis'] for v,h in sorted(edges)]
    result['loop_roles']=[]
    return result


def _import_stored_family(source,database):
    # Called inside the isolated worker, which already exposes the engine modules.
    import structural_burden as B
    source=Path(source).resolve();raw=source.read_bytes()
    data=json.loads(gzip.decompress(raw) if source.suffix=='.gz' else raw)
    name,rank=data['knot'],int(data['rank'])
    expected={(side,j) for side in ('U','V') for j in range(rank)}
    if {(p['side'],p['power']) for p in data['plans']}!=expected or len(data['plans'])!=len(expected):
        raise ValueError('Saved family is incomplete or has duplicate diagrams.')
    cache=ArtifactCache(database);prepared=[]
    existing_family=cache.get('DIAGRAM_FAMILY',family_binding(name))
    if existing_family is not None and int(existing_family['rank'])!=rank:
        raise ValueError('Stored family has a different basis length.')
    for row in data['plans']:
        side,power=row['side'],row['power']
        before=_label_saved_components(row['source_spec'],side,power)
        after=_label_saved_components(row['spec'],side,power)
        B.replay_moves(before,row['moves'],after)
        value={'spec':after,'enhancement':{
            'source_spec':before,'saved_moves':row['moves'],
            'import':{'source':str(source),'sha256':hashlib.sha256(raw).hexdigest(),
                      'geometry':data['geometry'],'moves_replayed':True,'optimizer_run':False}}}
        prepared.append((side,power,before,value))
    # Validate the complete family before publishing any records.
    for side,power,before,value in prepared:
        binding={'schema':'named-enhanced-diagram-v1','knot':name,'side':side,'power':power}
        cache.put('PERIPHERAL_ENHANCED',binding,value)
        cache.put('DIAGRAM_ENHANCED',enhancement_binding(before),value)
    family=cache.compute('DIAGRAM_FAMILY',family_binding(name),lambda:{'rank':rank,'geometry':data['geometry'],
                         'source_sha256':hashlib.sha256(raw).hexdigest()})
    if int(family['rank'])!=rank:raise ValueError('Stored family has a different basis length.')
    return {'knot':name,'rank':rank,'imported':len(prepared),'optimizer_run':False,'database':str(database)}


def import_stored_family(source,database):
    from . import _backend
    return _backend.call('import_diagram_family',{'source':str(Path(source).resolve()),
                         'database':str(Path(database).expanduser().resolve())})


if __name__=='__main__':
    from . import _backend
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('--database',type=Path,default=_backend.root()/'out/jonesrec_ops.sqlite')
    args=parser.parse_args()
    print(json.dumps(import_stored_family(args.source,args.database),indent=2))
