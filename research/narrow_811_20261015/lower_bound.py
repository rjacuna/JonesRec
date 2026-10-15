"""MILP lower bound: every ordering has a prefix of each cardinality k.

This is a lower bound for a fixed crossing graph, not for all projections.
The solver's dual bound is numerical; it is not an independent proof object.
"""
from pilot import *
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix
import argparse,math
ap=argparse.ArgumentParser();ap.add_argument('source');ap.add_argument('--seconds',type=float,default=30);args=ap.parse_args()
path=Path(args.source).resolve();row=json.loads(gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_text());spec=row['spec']
from collections import Counter
es=Counter(tuple(sorted((v,u))) for v,h,u,k,a,b in spec['edges'] if (v,h)<(u,k) and v!=u)
n=len(spec['order']);m=len(es);c=np.array([0.]*n+list(es.values()));A=lil_matrix((2*m+1,n+m));A[0,:n]=1
for i,(u,v) in enumerate(es):
 A[1+2*i,u]=1;A[1+2*i,v]=-1;A[1+2*i,n+i]=-1
 A[2+2*i,u]=-1;A[2+2*i,v]=1;A[2+2*i,n+i]=-1
records=[]
for k in sorted(set([n//4,n//3,n//2])):
 lo=np.full(2*m+1,-np.inf);hi=np.zeros(2*m+1);lo[0]=hi[0]=k
 r=milp(c,integrality=np.array([1]*n+[0]*m),bounds=Bounds(0,1),constraints=LinearConstraint(A.tocsr(),lo,hi),options={'time_limit':args.seconds,'mip_rel_gap':0})
 rec={'k':k,'status':int(r.status),'message':r.message,'objective':float(r.fun) if r.fun is not None else None,'dual_bound':float(r.mip_dual_bound) if hasattr(r,'mip_dual_bound') else None,'nodes':int(r.mip_node_count) if hasattr(r,'mip_node_count') else None}
 if r.x is not None:
  selected=[i for i in range(n) if r.x[i]>.5];assert len(selected)==k
  S=set(selected);cut=sum(w for (u,v),w in es.items() if (u in S)!=(v in S));assert cut<=r.fun+1e-5;rec.update(selected_vertices=selected,verified_cut=cut)
 records.append(rec);print(json.dumps({a:b for a,b in rec.items() if a!='selected_vertices'}),flush=True)
result={'source':str(path.relative_to(ROOT)),'records':records,'scope':'numerical MILP bound for fixed graph, not projection minimality','skein_contraction_performed':False}
target=HERE/(path.name.removesuffix('.json.gz')+'_lower_bound.json');assert not target.exists();target.write_text(json.dumps(result,indent=2)+'\n')
