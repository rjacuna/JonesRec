"""Export the actual width-32 relative U graph, retaining its marking sidecar."""
from pilot import *
from optimize_order import replay
from spherogram import Crossing,Link
from spherogram.links.orthogonal import OrthogonalLinkDiagram
import plink
f=json.loads(gzip.decompress((HERE/'coherent_family.json.gz').read_bytes()))
spec=next(r['spec'] for r in f['records'] if r['diagram']=='U' and r['core_power']==0)
e=U.edges_of(spec);vertices=[Crossing(v) for v in range(len(e)//4)]
for (v,h),((u,k),w) in e.items():vertices[v][h]=vertices[u][k]
link=Link(vertices);assert len(link.link_components)==1
print('DRAW',len(vertices),flush=True)
points,arrows,crossings=OrthogonalLinkDiagram(link).plink_data()
assert all((points[a][0]==points[b][0])^(points[a][1]==points[b][1]) for a,b in arrows)
manager=plink.LinkManager();manager.unpickle(points,arrows,crossings)
path=HERE/'8_11_marked_U_width32.lnk';assert not path.exists();path.write_text(manager.SnapPea_projection_file())
print('RECONSTRUCT',len(points),len(arrows),len(crossings),flush=True)
M=snappy.Manifold(str(path));sig=M.isometry_signature(of_link=True,ignore_orientation=False,verified=True)
assert sig==json.loads((HERE/'candidate_identity.json').read_text())['reference_signature']
g=M.fundamental_group()
r={'knot':'8_11','exported_object':'actual marked U vacuum graph with punctures forgotten ONLY in PLink','crossings':len(vertices),'profile':replay(spec,spec['order']),'marked_spec':spec,'vertices':points,'arrows':arrows,'crossing_data':crossings,'verified_oriented_link_signature':sig,'reconstructed_generators':g.generators(),'reconstructed_relators':g.relators(),'reconstructed_peripheral_words':g.peripheral_curves(),'tetrahedra':M.num_tetrahedra(),'skein_contraction_performed':False,'scope':'The sidecar retains relative winding, framing and contraction order. SnapPy does not reconstruct the selected core and slide marking.'}
(HERE/'marked_U_grid_sidecar.json.gz').write_bytes(gzip.compress(json.dumps(r).encode(),mtime=0))
print('VERIFIED',len(vertices),r['profile']['peak_cut'],sig,flush=True)
