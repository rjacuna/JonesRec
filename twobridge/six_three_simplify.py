"""Deterministic R3 search with immediate R1/R2 descent, durably checkpointed.

Every change uses graph_bracket's homology-preserving local moves. The
checkpoint includes the entire relative graph and accumulated bracket factor.
"""
import random,time
import graph_bracket as G
from skein_store import digest


def simplify(edges,store,steps=2000,seed=63):
    task=digest({'stage':'greedy-level-R3-v2','graph':G.canonical(edges),'seed':seed,'steps':steps})
    old=store.get(task,'result',0)
    if old:return G.decode(tuple(tuple(e) for e in old['edges'])),G.Poly({tuple(row[:-1]):row[-1] for row in old['factor']})
    e,f,_=G.simplify(edges);rng=random.Random(seed);seen=set();start=0
    def snapshot():return {'step':step+1,'edges':[list(row) for row in G.canonical(e)],
                         'factor':[[*m,c] for m,c in sorted(f.d.items())],
                         'seen':[[list(row) for row in key] for key in sorted(seen)]}
    slots=store.slots(task,'frontier')
    if slots:
        old=store.get(task,'frontier',max(map(int,slots)));start=old['step']
        e=G.decode(tuple(tuple(row) for row in old['edges']));f=G.Poly({tuple(row[:-1]):row[-1] for row in old['factor']})
        seen={tuple(tuple(row) for row in key) for key in old['seen']}
        # Both the visited set and step-derived randomness survive replay.
    print('simplify start',len(e)//4,'step',start,flush=True)
    for step in range(start,steps):
        faces=G.r3_faces(e);rng=random.Random(seed+step);rng.shuffle(faces)
        chosen=None
        for face in faces:
            candidate,ff,_=G.simplify(G.r3(e,face));key=G.canonical(candidate)
            if len(candidate)<len(e):chosen=(candidate,ff,key);break
            if chosen is None and key not in seen:chosen=(candidate,ff,key)
        if chosen is None:
            seen.clear()
            if not faces:break
            candidate,ff,_=G.simplify(G.r3(e,faces[0]));chosen=(candidate,ff,G.canonical(candidate))
        candidate,ff,key=chosen
        descent=len(candidate)<len(e)
        e=candidate;f=f*ff;seen.add(key)
        if descent:
            seen.clear();print('R3 descent step',step,'crossings',len(e)//4,flush=True)
        if descent or (step+1)%100==0:store.put(task,'frontier',step+1,snapshot())
    result=snapshot();store.put(task,'result',0,result)
    return e,f

if __name__=='__main__':
    from le_geometry import peripheral,as_curve
    from skein_store import Store
    from trefoil_pipeline import DEFAULT_DB
    e,loops=G.from_curves([as_curve(peripheral(13,5,0)[0])])
    simplify(e,Store(DEFAULT_DB))
