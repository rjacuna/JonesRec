"""Independent structural clearing and pinned-leaf/mutation audit."""
import copy,hashlib,json,math,time
from pathlib import Path
from check_physical_reduction_dag import replay
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def load(p,sha):
 b=p.read_bytes()
 if hashlib.sha256(b).hexdigest()!=sha:raise ValueError('immutable source drift')
 return json.loads(b)
def main():
 started=time.monotonic();p=load(OUT/'actual_physical_e0_pullback_char0_recipe.json','2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff');survey=load(OUT/'actual_physical_offset1_coordinate_classes.json','a1943f4710e60eaa7e5a9ad692cd80be41fc1e83de246345b3747e5650f92ab8')
 path=OUT/'skein_811_offset1_representative_scalar_dags.json';data=json.loads(path.read_bytes());wanted=[c['representative'] for c in survey['classes'] if c['representative'] not in [0,2,8]]
 if [d['representative'] for d in data['dags']]!=wanted or any(type(d['representative']) is not int for d in data['dags']):raise ValueError('representative selectors drift')
 C=dict(p['vectors']['original_C174_physical_row']);O=dict(p['vectors']['generic_old_main_moment1068']);S=dict(p['generic_third_weight_shapes']);reject=0
 for d in data['dags']:
  r=d['representative'];nodes=d['nodes'];bindings={b['fraction_id']:b['node'] for b in d['leaf_bindings']}
  for b in d['leaf_bindings']:
   i,j=b['fraction_id'],b['node']
   if type(j) is not int or not 0<=j<len(nodes) or (i is not None and type(i) is not int):raise ValueError('leaf index type')
   f=p['literal_fraction_catalog'][i] if i is not None else dict(numerator=[],denominator=[[[0,0,0],'1','1']]);L=math.lcm(*(int(den) for ts in f.values() if isinstance(ts,list) for e,num,den in ts))
   expected={key:[[e,int(num)*(L//int(den))] for e,num,den in f[key] if int(num)] for key in ['numerator','denominator']}
   if nodes[j]!=dict(op='rational_leaf',**expected):raise ValueError('pinned polynomial leaf drift')
  neg=d['negative_unit_node']
  if nodes[neg]!=dict(op='rational_leaf',numerator=[[[0,0,0],-1]],denominator=[[[0,0,0],1]]):raise ValueError('negative unit drift')
  def consume(i):
   n=nodes[i]
   if n['op']!='add':raise ValueError('expected input-minus-product tree')
   prod=nodes[n['right']]
   if prod['op']!='mul' or prod['left']!=neg:raise ValueError('negative scalar product drift')
   prod=nodes[prod['right']]
   if prod['op']!='mul':raise ValueError('output-times-shape drift')
   return n['left'],prod['left'],prod['right']
  cursor=d['output']
  for k in reversed(list(S)):
   cursor,l,z=consume(cursor)
   if l!=bindings[O.get(174*k+r)] or z!=bindings[S[k]]:raise ValueError('literal output/shape address drift')
  if cursor!=bindings[C.get(r)]:raise ValueError('literal input address drift')
  replay(d)
  mutation=copy.deepcopy(d);n=mutation['nodes'][bindings[C.get(r)]]['numerator'];n[0][1]+=1 if n[0][1]>0 else -1
  try:replay(mutation)
  except ArithmeticError:reject+=1
  else:raise AssertionError('nonzero input coefficient mutation accepted')
 report=dict(schema='811.offset1.scalar.literal.independent.readback.v1',artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),representatives_checked=len(wanted),pinned_input_output_shape_trees_checked=True,coefficient_mutations_rejected=reject,seconds=round(time.monotonic()-started,3),original_denominator_guards_required=True,actual_source_transport_proved=False,ann_all_proved=False)
 (OUT/'skein_811_offset1_representative_scalar_independent_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
