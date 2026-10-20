"""Determine the finite weight range from geometry, without skein states."""
import sys,json,gzip,time,hashlib
from pathlib import Path
from fractions import Fraction
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
from punctured_fusion import compile_morse
st=time.perf_counter()
source=ROOT/'research/narrow_62_20261015/presentation_family.json.gz'
f=json.loads(gzip.decompress(source.read_bytes()))['families']['7'];records={}
for side in ('U','V'):
 curve=[tuple(Fraction(v) for v in p) for p in f['source_polygons'][side]]
 d=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2));colors=('a','a')
 for kind,*args in d['instructions']:
  if kind=='cup':p=args[0];colors=colors[:p]+(1,1)+colors[p:]
  elif kind=='cap':p=args[0];colors=colors[:p]+colors[p+2:]
  elif kind=='crossing':p=args[0]-1;colors=colors[:p]+(colors[p+1],colors[p])+colors[p+2:]
  else:
   p,n=args;outside=colors[:p]+colors[p+n:]
   assert outside==(1,)*8
   records[side]={'exterior_strands':len(outside),'cut_colors':colors,'block':[p,n],'perturbation_certified':d['geometric_perturbation_certified'],'straightening':d['block_loop_certificate']}
   break
 else:raise ValueError('missing core loop')
r={'seconds':time.perf_counter()-st,'records':records,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'skein_states_constructed':0}
with (HERE/'cut_certificate.json').open('x') as f:json.dump(r,f,indent=2)
print(json.dumps(r),flush=True)
