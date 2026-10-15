"""Headless integer-grid PLink to SnapPy round trip for the closed knot 6_2."""
import json
from pathlib import Path
import snappy
import plink
from spherogram.links.orthogonal import OrthogonalLinkDiagram

HERE=Path(__file__).resolve().parent
link=snappy.Link('6_2')
drawing=OrthogonalLinkDiagram(link)
vertices, arrows, crossings=drawing.plink_data()
assert all(int(v)==v for point in vertices for v in point)
assert all((vertices[a][0]==vertices[b][0]) ^ (vertices[a][1]==vertices[b][1])
           for a,b in arrows)
manager=plink.LinkManager()
manager.unpickle(vertices,arrows,crossings)
projection=manager.SnapPea_projection_file()
target=HERE/'6_2_integer_grid.lnk'
if target.exists():assert target.read_text()==projection
else:target.write_text(projection)
reconstructed=snappy.Manifold(str(target))
original=link.exterior()
isometries=original.is_isometric_to(reconstructed,return_isometries=True)
assert isometries
maps=[{'cusp_maps':[[[int(v) for v in row] for row in m] for m in iso.cusp_maps()],
       'extends_to_link':bool(iso.extends_to_link())} for iso in isometries]
group=reconstructed.fundamental_group()
def signature(m):return m.isometry_signature(of_link=True,verified=True)
sig1,sig2=signature(original),signature(reconstructed)
assert sig1==sig2
result={'knot':'6_2','snappy':snappy.__version__,
        'grid_vertices':vertices,'grid_arrows':arrows,'crossings':crossings,
        'plink_PD':manager.PD_code(),'original_tetrahedra':original.num_tetrahedra(),
        'new_tetrahedra':reconstructed.num_tetrahedra(),
        'generators':group.generators(),'relators':group.relators(),
        'peripheral_words':group.peripheral_curves(),
        'verified_link_isometry_signature':sig1,'cusp_maps':maps,
        'snappy_returns_peripheral_words':True,
        'handlebody_core_or_attaching_slide_constructed':False,
        'scope':'closed knot only; not the relative U, V or slide diagrams',
        'skein_contraction_performed':False}
path=HERE/'plink_roundtrip.json'
if path.exists():raise FileExistsError(path)
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('grid_vertices','grid_arrows','crossings','plink_PD')}),flush=True)
