"""Coherent width plans by deleting parallel core components.

This erases actual link components from marked diagrams; it never multiplies
an evaluated relation or computes any skein coefficients.
"""
from pilot import *
from fractions import Fraction as F
from skein_store import digest
from width_search import normalize
from optimize_order import replay

def components(e):
 done=set();cs=[];owner={}
 for start in sorted(e):
  if start in done:continue
  h=start;wind=[0,0];ports=[]
  while h not in done:
   v,j=h;opp=(v,(j+2)%4);done.update((h,opp));ports.extend((h,opp));owner[h]=owner[opp]=len(cs)
   other,w=e[h];wind=[a+b for a,b in zip(wind,w)];h=(other[0],(other[1]+2)%4)
  assert h==start;cs.append({'winding':wind,'ports':ports,'self_crossings':0})
 for v in range(len(e)//4):
  if owner[v,0]==owner[v,1]:cs[owner[v,0]]['self_crossings']+=1
 return cs,owner

def collar_check(points):
 # The full collar contains every perturbed core used for powers <=25.
 # The peripheral itself is perturbed by <=102e-11 in each horizontal axis.
 # A spare 1e-4 margin in both boxes absorbs both perturbations.
 inner=[F('0.2501'),F('5.7499'),F('0.2501'),F('1.7499')]
 outer=[F('0.2259'),F('5.7741'),F('0.2259'),F('1.7741')]
 hits=[]
 for a,b in zip(points,points[1:]+points[:1]):
  if a[2]==b[2]:
   if a[2]!=F(1,2):continue
   ends=[a,b]
  else:
   t=(F(1,2)-a[2])/(b[2]-a[2])
   if not 0<=t<=1:continue
   q=tuple(x+t*(y-x) for x,y in zip(a,b));ends=[q,q]
  a,b=ends;lo,hi=F(0),F(1)
  for axis in (0,1):
   low,high=outer[2*axis:2*axis+2];d=b[axis]-a[axis]
   if not d:
    if not low<=a[axis]<=high:lo,hi=F(1),F(0);break
   else:
    t1,t2=(low-a[axis])/d,(high-a[axis])/d;lo=max(lo,min(t1,t2));hi=min(hi,max(t1,t2))
  if lo<=hi:
   for t in (lo,hi):
    q=[x+t*(y-x) for x,y in zip(a,b)]
    assert inner[0]<q[0]<inner[1] and inner[2]<q[1]<inner[3],('collar intersection',q)
  hits.append([[str(x) for x in v] for v in ends])
 return {'inner_box':list(map(str,inner)),'outer_box':list(map(str,outer)),'height':'1/2','maximum_core_power':25,'peripheral_plane_intersections':hits,'all_core_copies_parallel_in_disjoint_planar_collar':True,'perturbation_coordinate_bound':'102/100000000000'}

def restriction(spec,power,maximum):
 e=U.edges_of(spec);cs,owner=components(e)
 assert len(cs)==maximum+1 and not spec['loops']
 cores=[i for i,c in enumerate(cs) if c['self_crossings']==0 and tuple(c['winding']) in ((1,1),(-1,-1))]
 assert len(cores)==maximum
 peripheral=next(i for i in range(len(cs)) if i not in cores)
 assert all(owner[v,0]==peripheral or owner[v,1]==peripheral for v in range(len(e)//4))
 keep={peripheral,*cores[:power]}
 vertices={v for v in range(len(e)//4) if owner[v,0] in keep and owner[v,1] in keep}
 out={};paths={}
 for v in sorted(vertices):
  for h in range(4):
   src=(v,h);other,w=e[src];wind=list(w);path=[list(src)]
   while other[0] not in vertices:
    assert owner[other] in keep
    nxt=(other[0],(other[1]+2)%4);path.append(list(nxt));other,w=e[nxt];wind=[a+b for a,b in zip(wind,w)]
   out[src]=(other,tuple(wind));paths[src]=path
 assert all(out[other]==(h,tuple(-a for a in w)) for h,(other,w) in out.items())
 ren={v:i for i,v in enumerate(sorted(vertices))};order=[ren[v] for v in spec['order'] if v in vertices]
 result={'edges':[[ren[v],h,ren[u],k,*w] for (v,h),((u,k),w) in sorted(out.items())],
 'loops':[],'factor':spec['factor'],'order':order,'original_crossings':len(vertices),'contracted_crossings':len(vertices),
 'design':{'schema':'marked-parallel-core-deletion-v1','source_spec_sha256':digest(spec),'kept_components':sorted(keep),'core_power':power,'source_core_power':maximum,'source_framing_factor_retained':True}}
 p=replay(result,order);base=replay(spec,spec['order']);assert p['peak_cut']<=base['peak_cut']
 # Each retained edge traces a disjoint path in the source. This witnesses
 # the cut bound independently of how the source order was chosen.
 used=set()
 for h,(other,w) in out.items():
  if h>other:continue
  for port in paths[h]:
   oldother,_=e[tuple(port)];edge=tuple(sorted((tuple(port),oldother)));assert edge not in used;used.add(edge)
 return result,p,{'components':len(cs),'zero_self_crossing_cores':cores,'peripheral_component':peripheral,'kept_components':sorted(keep),'edge_disjoint_path_count':len(out)//2,'source_crossings':len(e)//4}

if __name__=='__main__':
 pilot=json.loads(gzip.decompress((HERE/'pilot.json.gz').read_bytes()))['families']['19']
 sources={n:next(r['spec'] for r in pilot['records'] if r['diagram']==n and r['core_power']==13) for n in ('U','V')}
 for n in ('left','right'):
  fam=json.loads(gzip.decompress((HERE/f'family_{n}.json.gz').read_bytes()));assert fam['selected_family_complete']
  sources[n]=next(r['spec'] for r in fam['records'] if r['core_power']==25)
 certs={n:collar_check([tuple(F(c) for c in v) for v in p]) for n,p in pilot['source_polygons'].items()}
 rows=[]
 for name in ('U','V','left','right'):
  maximum=13 if name in ('U','V') else 25
  for j in range(maximum+1):
   spec,p,proof=restriction(sources[name],j,maximum)
   spec['design']['collar_certificate_sha256']=digest(certs[name])
   rows.append({'diagram':name,'core_power':j,'spec':spec,'peak_cut':p['peak_cut'],'cut_area':p['cut_area'],'crossings':len(spec['order']),'restriction_certificate':proof})
  print(name,'source peak',replay(sources[name],sources[name]['order'])['peak_cut'],'family peak',max(r['peak_cut'] for r in rows if r['diagram']==name),flush=True)
 result={'knot':'8_11','presentation':[27,19],'reflect_z':True,'rank':14,'support_bound':39,'slide_maximum_core_power':25,'metric':'peak crossing-graph edge cut','sources':sources,'collar_certificates':certs,'records':rows,'all_required_inputs_covered':True,'skein_contraction_performed':False,'maximum_peak_cut':max(r['peak_cut'] for r in rows),'scope':'explicit width upper bounds for all 80 marked inputs; not minimum widths'}
 target=HERE/'coherent_family.json.gz';assert not target.exists();target.write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
 print('COMPLETE',len(rows),result['maximum_peak_cut'],flush=True)
