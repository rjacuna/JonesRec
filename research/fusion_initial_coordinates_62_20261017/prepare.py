import sys,json,gzip,time
from pathlib import Path
from fractions import Fraction
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
from le_geometry import as_curve
from u_support import support_witness,nodes,writhe
from punctured_fusion import compile_morse
st=time.perf_counter();family=json.loads(gzip.decompress((ROOT/'research/narrow_62_20261015/presentation_family.json.gz').read_bytes()))['families']['7'];designs={}
for side in ('U','V'):
 curve=[tuple(Fraction(v) for v in p) for p in family['source_polygons'][side]]
 witness=support_witness(as_curve(curve),search=True);i1,i2,i12=witness['intersections'];parity=(i1+i2)%2
 bounds={j:{'X':(i12-parity)//2,'y':min(i1,i2)+j,'total':(i1+i2-parity)//2+j} for j in range(9)}
 diagram=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
 required=sorted(set().union(*(set(nodes(b)) for b in bounds.values())))
 design={'diagram':diagram,'bounds':bounds,'parity':parity,'witness':witness,'framing':writhe(as_curve(curve))-diagram['writhes'][0],'nodes':required}
 designs[side]=design
 print(side,witness['intersections'],len(required),max(a for a,b in required),max(b for a,b in required),flush=True)
with (HERE/'design.json').open('x') as f:json.dump({'designs':designs,'seconds':time.perf_counter()-st},f,indent=2)
