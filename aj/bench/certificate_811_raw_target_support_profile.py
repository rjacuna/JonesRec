"""Small dependency profile of the unchanged raw8 rows and frozen color.

No fixed-fiber matrix is iterated as if it were an all-index color law.
The graph only identifies which literal source coordinates a prospective
larger invariant-family computation must retain.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
from sage.all import load
OUT=ROOT/'out/holonomic_source/parallel_811'
PINS=[
    ('actual_lower_first_relation_color_pilot_n2.sobj','df1e24e01a586c3212d95aa4281abbbe8ed135e7b460863b7fc2ceb97a6f83e2'),
    ('actual_integrated_augmented_color1319_n2.sobj','31f8d670ea48243a8a8a8715a00ed9d8fd6b2208f84de9d1e55953a9400a3201'),
]
BLOCKS=[('third_moments1068',0,1068),('actual_lower174',1068,1242),
        ('born3_moments55',1242,1297),('born3_lower11',1297,1308),('born3_terminal11',1308,1319)]


def main():
    origins=[]
    for name,pin in PINS:
        p=OUT/name;raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest()
        if digest!=pin:raise ValueError('frozen raw target/source-color profile pin differs')
        origins.append(dict(path=str(p),sha256=digest,bytes=len(raw)))
    target,color=[load(str(OUT/name)) for name,_ in PINS]
    Phi=color['color1319'];adj=[set() for _ in range(1319)]
    for (i,j),a in Phi.dict().items():
        if a:adj[int(i)].add(int(j))
    sys.setrecursionlimit(6000)
    serial=0;indices={};low={};stack=[];on_stack=set();components=[]
    def visit(v):
        nonlocal serial
        indices[v]=low[v]=serial;serial+=1;stack.append(v);on_stack.add(v)
        for w in adj[v]:
            if w not in indices:
                visit(w);low[v]=min(low[v],low[w])
            elif w in on_stack:low[v]=min(low[v],indices[w])
        if low[v]==indices[v]:
            group=[]
            while True:
                w=stack.pop();on_stack.remove(w);group.append(w)
                if w==v:break
            components.append(sorted(group))
    for i in range(1319):
        if i not in indices:visit(i)
    membership={v:i for i,c in enumerate(components) for v in c}
    def profile(rows):
        support=sorted({i for r in rows.rows() for i,a in enumerate(r) if a})
        reached=set(support);pending=list(support);levels=[len(reached)]
        while pending:
            new=set().union(*(adj[v] for v in pending))-reached
            if not new:break
            reached.update(new);pending=sorted(new);levels.append(len(reached))
        groups=sorted({membership[v] for v in reached})
        return dict(row_nonzero=[sum(bool(a) for a in r) for r in rows.rows()],
                    row_support_union=support,row_support_by_source_block={name:sum(a<=i<b for i in support) for name,a,b in BLOCKS},
                    sampled_dependency_closure=sorted(reached),sampled_dependency_growth=levels,
                    sampled_dependency_by_source_block={name:sum(a<=i<b for i in reached) for name,a,b in BLOCKS},
                    sampled_reached_component_sizes=sorted([len(components[i]) for i in groups],reverse=True),
                    sampled_largest_reached_components=[components[i] for i in groups if len(components[i])>8])
    result=dict(schema='unchanged.raw8.actual.source.dependency.profile.v1',sources=origins,
                field=dict(prime=1000003,v=4,n=2),source_blocks=[1068,174,55,11,11],
                unchanged_raw8=profile(target['unchanged_raw_target_rows']),
                modulo_genuine384_raw8=profile(target['unchanged_raw_target_projection']),
                sampled_graph_total_component_count=len(components),
                sampled_graph_maximum_component_size=max(map(len,components)),
                raw_operator_sha256='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
                raw_operator_integer_rows=457100,raw_target_divided=False,
                frozen_Phi_not_iterated_as_actual_all_index_transport=True,
                sampled_zero_pattern_not_claimed_generic=True,generic_stable_target_family_proved=False,
                all_index_kernel_certificate_complete=False,ann_all_proved=False)
    destination=OUT/'actual_raw8_source_dependency_profile_n2.json'
    if destination.exists():raise ValueError('preserve completed unchanged raw target support profile')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    digest=hashlib.sha256(destination.read_bytes()).hexdigest()
    print(json.dumps(dict(path=str(destination),sha256=digest,bytes=destination.stat().st_size,
        support_counts={label:r['row_support_by_source_block'] for label,r in [('original',result['unchanged_raw8']),('projected',result['modulo_genuine384_raw8'])]},
        graph_closure_counts={label:r['sampled_dependency_by_source_block'] for label,r in [('original',result['unchanged_raw8']),('projected',result['modulo_genuine384_raw8'])]},
        maximum_component=result['sampled_graph_maximum_component_size'])),flush=True)


if __name__=='__main__':main()
