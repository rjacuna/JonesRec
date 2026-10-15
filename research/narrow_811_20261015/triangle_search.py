"""Exact relative PL simplification, with every required core held fixed."""
from pilot import *
from fractions import Fraction as F
from polygon_simplify import simplify_polygon,meets_triangle,cross
from geometry_certificate import sub,dot,certify_polygon
import relative_fusion as RF
jmax=25
f=json.loads(gzip.decompress((HERE/'pilot.json.gz').read_bytes()))['families']['19']
points=[tuple(F(c) for c in v) for v in f['source_polygons']['U']]
obs=[((F(x),F(1),F(0)),(F(x),F(1),F(1))) for x in (1,5)]
for curve in basis(jmax):
 for a,b,layer,_ in curve.segments():obs.append(((*a,F(1,2)),(*b,F(1,2))))
t=time.perf_counter();new,moves=simplify_polygon(points,obs)
# Independent replay from the original polygon, checking the whole changing link.
replay=list(points)
for move in moves:
 i=move['vertex'];n=len(replay);a,b,c=replay[i-1],replay[i],replay[(i+1)%n]
 assert [[str(v) for v in p] for p in (a,b,c)]==move['triangle']
 if move['collinear']:assert cross(sub(b,a),sub(c,a))==(0,0,0) and dot(sub(b,a),sub(b,c))<=0
 else:
  assert not any(meets_triangle(a,b,c,replay[j],replay[(j+1)%n],allowed=(a,c)) for j in range(n) if j not in ((i-1)%n,i))
  assert not any(meets_triangle(a,b,c,d,e) for d,e in obs)
 replay.pop(i)
assert replay==new
checks=certify_polygon(new)
result={'source_presentation':[27,19],'reflect_z':True,'source_vertices':len(points),'new_vertices':len(new),'source':[[str(c) for c in v] for v in points],'output':[[str(c) for c in v] for v in new],'moves':moves,'obstacles':[[[str(c) for c in v] for v in seg] for seg in obs],'core_obstacles':jmax,'independent_move_replay_passed':True,'perturbation_check':checks,'skein_contraction_performed':False,'records':[]}
for j in (0,13):
 spec,_=U.compile_diagram([as_curve(new)]+basis(j),r3=200,beam=50)
 row={'diagram':'U','core_power':j,**profile(U.edges_of(spec),spec['order']),'spec':spec}
 result['records'].append(row)
 (HERE/'triangle_search.json.gz').write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
 print('TRIANGLE',len(points),len(new),json.dumps({k:v for k,v in row.items() if k!='spec'}),time.perf_counter()-t,flush=True)
