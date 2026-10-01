"""Read saved Sage local-factor data; enumerate classes without any rank search.

Run with sage -python. This is a diagnostic, not a Lean certificate. Missing
orders are filled ONLY for a single simple singular point, using the exact
k-independent Smith formula already in out/casmin/C/hypsys.py. No window
unimodularity or arbitrary-order cover is inferred from search exhaustion.
"""
import argparse
import copy
import json
from pathlib import Path
from factor_local_classes import enumerate_candidates


def diagnose(path, orders):
    from sage.all import load
    loc = copy.deepcopy(load(str(path)))
    n = int(loc['n'])
    orbit_records = []
    for can, ob in loc['orbits'].items():
        o = ob['o']; provenance = {}
        for k in orders:
            if not 0 < k < n:
                raise ValueError('requested order outside 1..n-1')
            if k in ob['div']:
                provenance[k] = 'saved'
                continue
            if o['a'] != o['b'] or tuple(o['pts'][o['a']]) not in ((1,0),(0,1)):
                raise ValueError('missing local data: no cheap single-simple-point formula applies')
            a = o['a']; e0,e1 = o['pts'][a]
            ob['div'][k] = {'dL': {a:0,a+1:0 if e1==0 else -1},
                           'dR': {a:0 if e0==0 else -1,a+1:0},
                           'lo':-e1,'hi':e0,'exact':True,
                           'smith_full':[0]*(n-1)+[e0-e1]}
            provenance[k] = 'single-simple-point Smith formula'
        orbit_records.append(dict(degree=int(ob['deg']), window=[int(o['a']),int(o['b'])],
            points={str(j):list(map(int,pair)) for j,pair in o['pts'].items()},
            window_determinant_valuation=sum(int(a-b) for a,b in o['pts'].values()),
            orders={str(k):dict(growth=[int(ob['div'][k]['lo']),int(ob['div'][k]['hi'])],
                               smith=list(map(int,ob['div'][k]['smith_full'])), provenance=provenance[k])
                    for k in orders}))
    edges = {name:[dict(slope=int(gamma),degree=int(f.degree()),multiplicity=int(m),
                        irreducible=bool(f.is_irreducible())) for gamma,f,m in loc[name]]
             for name in ('roots0','rootsoo')}
    results = {}
    for k in orders:
        candidates,stats = enumerate_candidates(loc,k)
        fq_candidates,_ = enumerate_candidates(loc,k,require_nonnegative_degree=False)
        fq_growth = {}
        for c in fq_candidates:
            key = ','.join(map(str,c['growth']))
            fq_growth[key] = fq_growth.get(key,0)+1
        by_growth = {}
        for c in candidates:
            key = ','.join(map(str,c['growth']))
            group = by_growth.setdefault(key,dict(count=0,dmax=None,dmin=None))
            d = int(c['d']);group['count'] += 1
            group['dmax'] = d if group['dmax'] is None else max(d,group['dmax'])
            group['dmin'] = d if group['dmin'] is None else min(d,group['dmin'])
        results[str(k)] = dict(raw_classes=int(stats['S0']*stats['growth_vectors']),
            fuchs_qpower_classes_before_degree=len(fq_candidates),
            fuchs_qpower_growth_before_degree=fq_growth,
            compatible_nonnegative_degree_classes=len(candidates),
            dmax=max((int(c['d']) for c in candidates),default=None),
            dmin=min((int(c['d']) for c in candidates),default=None),
            stats={key:int(value) for key,value in stats.items()},by_growth=by_growth)
    return dict(source=str(path),operator_order=n,q=int(loc['g']),orbits=orbit_records,edges=edges,
                orders=results,rank_search_performed=False,
                current_system_bridge_scope=dict(
                    all_growth_ranges_zero=all(row['growth']==[0,0] for ob in orbit_records for row in ob['orders'].values()),
                    all_edge_factors_linear=all(e['degree']==1 for es in edges.values() for e in es)),
                certificate_status='diagnostic_only_not_kernel_verified')


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path)
    ap.add_argument('--orders',default='2,9')
    args=ap.parse_args()
    print(json.dumps(diagnose(args.source,[int(k) for k in args.orders.split(',')]),indent=2))
