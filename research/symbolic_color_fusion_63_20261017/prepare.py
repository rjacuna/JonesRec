import sys,json,gzip,time,hashlib,os
from pathlib import Path
from fractions import Fraction
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1];sys.path.insert(0,str(ROOT/'twobridge'))
from le_geometry import as_curve
from figure_eight_fused_residual import diagram_record
from k811_longitude_first_jet import basis
from punctured_fusion import compile_morse
from u_support import writhe
import structural_burden as B
st=time.perf_counter()
source=ROOT/'research/r8a_63_20261017/frozen_inputs.json.gz'
launchpath=ROOT/'out/certification_63_20261015/launch.json.gz'
frozen=json.loads(gzip.decompress(source.read_bytes()));launch=json.loads(gzip.decompress(launchpath.read_bytes()))
points={s:[tuple(Fraction(v) for v in p) for p in pts] for s,pts in launch['polygons'].items()}
for row in frozen['plans']:
 assert row['baseline']['design']['geometry']==diagram_record([as_curve(points[row['side']])]+basis(row['power']))
 B.replay_moves(row['baseline'],row['moves'],row['spec'])
print('VERIFIED enhanced plans',len(frozen['plans']),flush=True)
designs={}
for side,pts in points.items():
 d=compile_morse([pts],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2));colors=('a','a')
 for e in d['instructions']:
  kind,*args=e
  if kind=='cup':p=args[0];colors=colors[:p]+(1,1)+colors[p:]
  elif kind=='cap':p=args[0];colors=colors[:p]+colors[p+2:]
  elif kind=='crossing':p=args[0]-1;colors=colors[:p]+(colors[p+1],colors[p])+colors[p+2:]
  else:
   p,n=args;outside=colors[:p]+colors[p+n:];assert all(c==1 for c in outside)
   print(side,'block',p,n,'exterior',len(outside),'events',len(d['instructions']),flush=True)
   assert n in (2,4)
   degree=len(outside)+1
   break
 designs[side]={'diagram':d,'framing':writhe(as_curve(pts))-d['writhes'][0],'surface_writhe':writhe(as_curve(pts)),'maximum_power':launch['rank']-1 if side in ('U','V') else 2*launch['rank']-3,'cut_exterior_strands':len(outside)}
record={'rank':launch['rank'],'designs':designs,'seconds':time.perf_counter()-st,'enhanced_plans_verified':len(frozen['plans']),'enhanced_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'marked_geometry_sha256':hashlib.sha256(launchpath.read_bytes()).hexdigest(),'geometry_identification':launch['verified_link_signature']}
with (HERE/'design.json').open('x') as f:json.dump(record,f,sort_keys=True);f.flush();os.fsync(f.fileno())
