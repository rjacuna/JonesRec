"""Export the actual narrowed U(1) crossing graph as a PLink integer grid.

The accompanying sidecar preserves the relative winding and framing data
that a closed-knot PLink file and its SnapPy exterior do not contain.
"""
import gzip
import json
from pathlib import Path
import sys
import snappy,plink
from spherogram import Crossing,Link
from spherogram.links.orthogonal import OrthogonalLinkDiagram
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from width_search import decode,profile
HERE=Path(__file__).resolve().parent
plain=HERE/'presentation_family.json'
family=json.loads(plain.read_text() if plain.exists() else
                  gzip.decompress((HERE/'presentation_family.json.gz').read_bytes()))
spec=next(r['spec'] for r in family['families']['7']['records']
          if r['diagram']=='U' and r['core_power']==0)
edges=decode(spec['edges'])
vertices=[Crossing(v) for v in range(len(edges)//4)]
for (v,h),((u,k),w) in edges.items():vertices[v][h]=vertices[u][k]
link=Link(vertices)
assert len(link.link_components)==1
grid=OrthogonalLinkDiagram(link)
points,arrows,crossings=grid.plink_data()
assert all((points[a][0]==points[b][0])^(points[a][1]==points[b][1]) for a,b in arrows)
manager=plink.LinkManager();manager.unpickle(points,arrows,crossings)
path=HERE/'6_2_narrow_U_vacuum.lnk'
text=manager.SnapPea_projection_file()
if path.exists():assert path.read_text()==text
else:path.write_text(text)
recovered=snappy.Manifold(str(path))
identity=json.loads((HERE/'presentation_identity.json').read_text())
signature=recovered.isometry_signature(of_link=True,ignore_orientation=False,verified=True)
assert signature==identity['original_Les_polygon_signature']
group=recovered.fundamental_group()
sidecar={'knot':'6_2','exported_object':'U vacuum peripheral curve, with punctures forgotten in PLink only',
         'crossings':len(edges)//4,'contraction_profile':profile(edges,spec['order']),
         'vertices':points,'arrows':arrows,'crossing_data':crossings,
         'marked_skein_spec':spec,'verified_oriented_link_signature':signature,
         'recovered_generators':group.generators(),'recovered_relators':group.relators(),
         'recovered_peripheral_words':group.peripheral_curves(),
         'new_tetrahedra':recovered.num_tetrahedra(),
         'skein_contraction_performed':False,
         'warning_scope':'PLink geometry is closed-knot data; relative winding and framing are retained by this sidecar, not inferred from SnapPy'}
target=HERE/'narrow_U_grid_sidecar.json'
if target.exists():raise FileExistsError(target)
target.write_text(json.dumps(sidecar,indent=2)+'\n')
print(json.dumps({k:v for k,v in sidecar.items() if k not in ('vertices','arrows','crossing_data','marked_skein_spec')}),flush=True)
