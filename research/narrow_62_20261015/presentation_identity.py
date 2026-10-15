"""Identify the actual Lê polygon knot and fix the narrower presentation's mirror."""
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from le_geometry import knot,project_pd
import snappy,plink
from spherogram.links.orthogonal import OrthogonalLinkDiagram
HERE=Path(__file__).resolve().parent


def signature(m):
    return m.isometry_signature(of_link=True,ignore_orientation=False,verified=True)


reference=snappy.Link(project_pd(knot(11,3)[0]))
reference.simplify('global')
ref_ext=reference.exterior()
ref_sig=signature(ref_ext)
candidate=snappy.Link(project_pd(knot(11,7)[0]))
candidate.simplify('global')
candidate_sig=signature(candidate.exterior())
mirror_sig=signature(candidate.mirror().exterior())
assert (candidate_sig==ref_sig) != (mirror_sig==ref_sig)
mirror_needed=candidate_sig!=ref_sig
selected=candidate.mirror() if mirror_needed else candidate
drawing=OrthogonalLinkDiagram(selected)
vertices,arrows,crossings=drawing.plink_data()
manager=plink.LinkManager();manager.unpickle(vertices,arrows,crossings)
projection=manager.SnapPea_projection_file()
target=HERE/'6_2_narrow_presentation.lnk'
if target.exists():assert target.read_text()==projection
else:target.write_text(projection)
reconstructed=snappy.Manifold(str(target))
assert signature(reconstructed)==ref_sig
g=reconstructed.fundamental_group()
reference_name=snappy.Manifold('6_2')
name_sig=signature(reference_name)
name_mirror=reference_name.copy();name_mirror.reverse_orientation()
assert ref_sig in (name_sig,signature(name_mirror))
result={'knot':'6_2','original_presentation':[11,3],'candidate_presentation':[11,7],
        'candidate_reflect_z':mirror_needed,
        'reflection_if_required':'(x,y,z) maps to (x,y,1-z), applied to peripheral AND both slide polygons',
        'original_Les_polygon_signature':ref_sig,'candidate_unmirrored_signature':candidate_sig,
        'candidate_mirrored_signature':mirror_sig,
        'selected_PLink_roundtrip_signature':signature(reconstructed),
        'orientation_and_peripheral_marking_checked':True,
        'original_polygon_same_hand_as_snappy_name':ref_sig==name_sig,
        'source_PD_crossings_after_simplification':len(reference.crossings),
        'candidate_PD_crossings_after_simplification':len(selected.crossings),
        'new_generators':g.generators(),'new_relators':g.relators(),
        'new_peripheral_words':g.peripheral_curves(),
        'schubert_arithmetic':{'3_times_7_mod_11':(3*7)%11},
        'skein_contraction_performed':False}
path=HERE/'presentation_identity.json'
if path.exists():raise FileExistsError(path)
path.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
