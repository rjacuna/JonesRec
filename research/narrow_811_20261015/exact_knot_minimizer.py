"""Exact cutwidth minimizer for the closed 8_11 knot, not its marked U graph."""
from pilot import *
from collections import Counter
import plink
from spherogram.links.orthogonal import OrthogonalLinkDiagram
L=snappy.Link('8_11')
ref=json.loads((HERE/'candidate_identity.json').read_text())['reference_signature']
if L.exterior().isometry_signature(of_link=True,ignore_orientation=False,verified=True)!=ref:L=L.mirror()
assert L.exterior().isometry_signature(of_link=True,ignore_orientation=False,verified=True)==ref
n=len(L.crossings);assert n==8
adj=[Counter(L.crossings.index(c.adjacent[h][0]) for h in range(4)) for c in L.crossings]
cuts=[sum(w for v in range(n) if mask>>v&1 for u,w in adj[v].items() if not mask>>u&1) for mask in range(1<<n)]
best=[0]+[4*n]*((1<<n)-1);parent=[None]*(1<<n)
for mask in range(1,1<<n):
 best[mask],parent[mask]=min((max(best[mask^(1<<v)],cuts[mask]),v) for v in range(n) if mask>>v&1)
mask=(1<<n)-1;order=[]
while mask:
 v=parent[mask];order.append(v);mask^=1<<v
order.reverse();assert best[-1]==4
prefix=0;profile=[]
for v in order:prefix|=1<<v;profile.append(cuts[prefix])
assert max(profile)==4
points,arrows,crossings=OrthogonalLinkDiagram(L).plink_data()
assert all(all(float(x).is_integer() for x in p) for p in points)
assert all((points[a][0]==points[b][0])^(points[a][1]==points[b][1]) for a,b in arrows)
manager=plink.LinkManager();manager.unpickle(points,arrows,crossings)
path=HERE/'8_11_width4.lnk';assert not path.exists();path.write_text(manager.SnapPea_projection_file())
M=snappy.Manifold(str(path));sig=M.isometry_signature(of_link=True,ignore_orientation=False,verified=True);assert sig==ref
G=M.fundamental_group()
result={'knot':'8_11','metric':'peak crossing-graph edge cut','scope':'closed unmarked knot projection; NOT the relative peripheral/core/slide diagrams','crossings':n,'PD_code':L.PD_code(),'optimal_order':order,'cut_profile':profile,'subsets_exhausted':1<<n,'subset_cuts':cuts,'subset_optima':best,'parent':parent,'minimum_width_fixed_graph':best[-1],'minimum_width_all_closed_knot_projections':4,'global_lower_bound_reason':'All cuts of a 4-regular graph are even. Width <=2 forces a self-loop at the first crossing. For a one-component planar diagram this is a removable Reidemeister-I monogon on S^2; deletion preserves width <=2. Induction gives the unknot. SnapPy verified 8_11 is hyperbolic, hence nontrivial.','vertices':points,'arrows':arrows,'crossing_data':crossings,'verified_oriented_link_signature':sig,'reconstructed_generators':G.generators(),'reconstructed_relators':G.relators(),'reconstructed_peripheral_words':G.peripheral_curves(),'skein_contraction_performed':False,'lost_marking_warning':'This PLink diagram supplies no handlebody core or attaching-slide marking. Width 4 is not a bound for U or V.'}
assert M.verify_hyperbolicity()[0]
result['hyperbolicity_verified']=True
corners=[[int(x)//10,int(y)//10] for x,y in points]
assert all(10*a==x and 10*b==y for (a,b),(x,y) in zip(corners,points))
walk=[]
for a,b in arrows:
 x,y=corners[a];xx,yy=corners[b];dx=(xx>x)-(xx<x);dy=(yy>y)-(yy<y)
 while (x,y)!=(xx,yy):walk.append([x,y]);x+=dx;y+=dy
walk.append(walk[0])
assert all(abs(a[0]-b[0])+abs(a[1]-b[1])==1 for a,b in zip(walk,walk[1:]))
result.update(unit_lattice_corners=corners,unit_taxicab_walk=walk,unit_grid_span=[7,6])
(HERE/'exact_knot_minimizer.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('subset_cuts','subset_optima','parent','vertices','arrows','crossing_data')}),flush=True)
