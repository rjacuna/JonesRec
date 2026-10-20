"""Bind symbolic fusion to the saved enhanced 8_11 family and verified slides."""
import sys,json,gzip,hashlib,time
from pathlib import Path
from fractions import Fraction
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'twobridge'),str(ROOT/'research/preparation_811_20261015')]
from enhanced_certification import export
from le_geometry import as_curve
from figure_eight_fused_residual import diagram_record
from k811_longitude_first_jet import basis
from punctured_fusion import compile_morse
from u_support import writhe
from matrix_inputs import load
import structural_burden as B

def main():
 start=time.monotonic();path=ROOT/'research/r8a_811_20261017/frozen_inputs.json.gz'
 inputs=json.loads(gzip.decompress(path.read_bytes()))
 points={s:[tuple(Fraction(v) for v in p) for p in ps] for s,ps in inputs['polygons'].items()}
 if inputs['knot']!='8_11' or inputs['rank']!=14:raise ValueError('wrong frozen family')
 print('VERIFY_SAVED_ENHANCED_PLANS',flush=True)
 geometry_checks=0;collar_rows=0;bound=set()
 for row in inputs['plans']:
  expected=diagram_record([as_curve(points[row['side']])]+basis(row['power']))
  original=row['source_spec']['design']
  if 'geometry' in original:
   if original['geometry']!=expected:raise ValueError('saved marked geometry mismatch')
   geometry_checks+=1
   if row['power']==0:bound.add(row['side'])
  else:
   if original.get('schema')!='marked-parallel-core-deletion-v1' or original.get('core_power')!=row['power']:
    raise ValueError('unknown saved collar provenance')
   collar_rows+=1
  B.replay_moves(row['source_spec'],row['moves'],row['spec'])
 if bound!={'U','V'}:raise ValueError('base peripheral geometry missing')
 print('VERIFY_SAVED_SLIDES',flush=True)
 slides,provenance=load(ROOT/inputs['slides_file'])
 print('COMPILE_SYMBOLIC_CUT',flush=True)
 designs={}
 for side in ('U','V'):
  curve=points[side];diagram=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
  w=writhe(as_curve(curve))
  designs[side]={'diagram':diagram,'framing':w-diagram['writhes'][0],'surface_writhe':w,'maximum_power':13}
  cut=next(i for i,e in enumerate(diagram['instructions']) if e[0]=='block_loop')
  print(side,'events',len(diagram['instructions']),'cut',diagram['instructions'][cut],flush=True)
 record={'rank':14,'designs':designs,'saved_slides':{s:[[[*m,c] for m,c in sorted(slides[s,j].items())] for j in range(26)] for s in ('left','right')}}
 export(HERE/'design.json',record)
 export(HERE/'inputs.json',{'knot':'8_11','geometry':inputs['geometry'],'operator':inputs['operator'],
                           'honest_J2':inputs['honest_J2'],'saved_family_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                           'verified_enhanced_plans':len(inputs['plans']),'direct_geometry_checks':geometry_checks,'saved_collar_rows':collar_rows,'slide_provenance':provenance,
                           'preparation_seconds':time.monotonic()-start})
 print('PREPARED',time.monotonic()-start,flush=True)
if __name__=='__main__':main()
