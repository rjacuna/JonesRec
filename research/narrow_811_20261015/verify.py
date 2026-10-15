"""Independent receipt verifier: Python standard library, no skein imports."""
import gzip,json,hashlib
from pathlib import Path
H=Path(__file__).resolve().parent
read=lambda p:json.loads(gzip.decompress(p.read_bytes()))
def digest(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()).hexdigest()
def edges(spec):return {(v,h):((u,k),(a,b)) for v,h,u,k,a,b in spec['edges']}
def cuts(spec):
 e=edges(spec);order=spec['order'];n=len(e)//4
 assert len(e)==4*n and sorted(order)==list(range(n))
 boundary=set();ans=[]
 for v in order:
  for h in range(4):
   other,w=e[v,h];assert e[other]==((v,h),tuple(-a for a in w))
   if other[0]==v:continue
   edge=tuple(sorted(((v,h),other)))
   if edge in boundary:boundary.remove(edge)
   else:boundary.add(edge)
  ans.append(len(boundary))
 assert not boundary
 return max(ans,default=0),sum(ans),ans
coherent=read(H/'coherent_family.json.gz');selected=read(H/'selected_family.json.gz')
expected={(n,j) for n in ('U','V','left','right') for j in range(14 if n in ('U','V') else 26)}
assert len(expected)==80
for fam in (coherent,selected):
 assert {(r['diagram'],r['core_power']) for r in fam['records']}==expected
 for r in fam['records']:
  peak,area,profile=cuts(r['spec']);assert (peak,area)==(r['peak_cut'],r['cut_area'])
 assert max(r['peak_cut'] for r in fam['records'])==34
# Reconstruct every component-deletion graph independently by tracing source
# paths. Every spliced edge must have the sum of its source winding labels.
for r in coherent['records']:
 source=coherent['sources'][r['diagram']];e=edges(source);spec=r['spec'];d=spec['design']
 assert d['source_spec_sha256']==digest(source)
 assert d['collar_certificate_sha256']==digest(coherent['collar_certificates'][r['diagram']])
 # Union-find on opposite ports and diagram edges gives link components.
 parent={h:h for h in e}
 def find(h):
  while parent[h]!=h:parent[h]=parent[parent[h]];h=parent[h]
  return h
 def union(a,b):parent[find(a)]=find(b)
 for (v,h),(other,w) in e.items():union((v,h),other);union((v,h),(v,(h+2)%4))
 groups={}
 for h in e:groups.setdefault(find(h),[]).append(h)
 groups=sorted(groups.values(),key=min);owner={h:i for i,g in enumerate(groups) for h in g}
 assert len(groups)==d['source_core_power']+1
 keep=set(d['kept_components']);verts=sorted(v for v in range(len(e)//4) if owner[v,0] in keep and owner[v,1] in keep);ren={v:i for i,v in enumerate(verts)}
 assert spec['order']==[ren[v] for v in source['order'] if v in ren]
 expected_edges={};used=set()
 for v in verts:
  for h in range(4):
   cur=(v,h);wind=[0,0];path=[]
   while True:
    other,w=e[cur];wind=[a+b for a,b in zip(wind,w)];path.append(tuple(sorted((cur,other))))
    if other[0] in ren:break
    assert owner[other] in keep;cur=(other[0],(other[1]+2)%4)
   expected_edges[ren[v],h]=((ren[other[0]],other[1]),tuple(wind))
   if (v,h)<other:
    assert not used.intersection(path);used.update(path)
 assert edges(spec)==expected_edges and spec['factor']==source['factor'] and spec['loops']==[]
 assert cuts(spec)[0]<=cuts(source)[0]
 # Any deleted component has no self-crossings, hence contributes no R1
 # framing scalar. Input cores are planar, mutually disjoint zero-framed copies.
 for i,g in enumerate(groups):
  if i not in keep:assert all(owner[v,0]!=owner[v,1] for v,h in g)
# Check the eight-crossing DP from the PD rather than its cached edge list.
k=json.loads((H/'exact_knot_minimizer.json').read_text());pd=k['PD_code'];n=len(pd);arc={}
for v,row in enumerate(pd):
 for h,a in enumerate(row):arc.setdefault(a,[]).append((v,h))
assert all(len(x)==2 for x in arc.values())
es=[(a[0],b[0]) for a,b in arc.values()]
cc=[sum(((mask>>v)&1)!=((mask>>u)&1) for v,u in es) for mask in range(1<<n)]
dp=[0]+[99]*((1<<n)-1)
for mask in range(1,1<<n):dp[mask]=min(max(dp[mask^(1<<v)],cc[mask]) for v in range(n) if mask>>v&1)
assert cc==k['subset_cuts'] and dp==k['subset_optima'] and dp[-1]==4
mask=0;prof=[]
for v in k['optimal_order']:mask|=1<<v;prof.append(cc[mask])
assert prof==k['cut_profile']==[4]*7+[0]
walk=k['unit_taxicab_walk'];assert walk[0]==walk[-1] and len(walk)==41
assert all(abs(a[0]-b[0])+abs(a[1]-b[1])==1 for a,b in zip(walk,walk[1:]))
marked=read(H/'marked_U_grid_sidecar.json.gz');assert cuts(marked['marked_spec'])[0]==32
assert marked['verified_oriented_link_signature']==k['verified_oriented_link_signature']==json.loads((H/'candidate_identity.json').read_text())['reference_signature']
result={'coherent_diagrams_verified':80,'selected_diagrams_verified':80,'component_deletion_winding_and_framing_replays':80,'complete_family_maximum_width':34,'closed_knot_exact_subset_count':256,'closed_knot_minimum_width':4,'unit_lattice_steps':40,'marked_U_export_width':32,'closed_and_marked_PLink_oriented_signatures_agree':True,'skein_contraction_performed':False}
(H/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
