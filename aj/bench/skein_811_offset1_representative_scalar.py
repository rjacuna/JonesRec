"""Pinned literal old-box scalar reductions; no source transport or Ann claim."""
import argparse, hashlib, json, math
from pathlib import Path
from check_physical_reduction_dag import replay
from skein_811_offset1_literal_lean_export import polynomial
ROOT=Path(__file__).resolve().parents[2]; OUT=ROOT/'out/holonomic_source/parallel_811'
def pin(path,sha):
 b=path.read_bytes()
 if hashlib.sha256(b).hexdigest()!=sha:raise ValueError('pinned input drift')
 return json.loads(b)
def leaf(f):
 L=math.lcm(*(int(d) for ts in [f['numerator'],f['denominator']] for e,n,d in ts))
 def integer(ts):return [[e,int(n)*(L//int(d))] for e,n,d in ts if int(n)]
 return dict(op='rational_leaf',numerator=integer(f['numerator']),denominator=integer(f['denominator']))
def main():
 p=argparse.ArgumentParser();p.add_argument('--lean-representative',type=int);p.add_argument('--all-lean',action='store_true');a=p.parse_args()
 packet=pin(OUT/'actual_physical_e0_pullback_char0_recipe.json','2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff')
 survey=pin(OUT/'actual_physical_offset1_coordinate_classes.json','a1943f4710e60eaa7e5a9ad692cd80be41fc1e83de246345b3747e5650f92ab8')
 C=dict(packet['vectors']['original_C174_physical_row']);O=dict(packet['vectors']['generic_old_main_moment1068']);S=dict(packet['generic_third_weight_shapes'])
 if S!={0:126,1:127,4:128}:raise ValueError('shape map drift')
 artifacts=[]
 reps=[c['representative'] for c in survey['classes'] if c['representative'] not in [0,2,8]]; reports=[]
 for r in reps:
  nodes=[]; refs={}
  def fid(i):
   if i is None:
    key='zero'; f=dict(numerator=[],denominator=[[[0,0,0],'1','1']])
   else:key=i;f=packet['literal_fraction_catalog'][i]
   if key not in refs:refs[key]=len(nodes);nodes.append(leaf(f))
   return refs[key]
  def op(name,l,r):nodes.append(dict(op=name,left=l,right=r));return len(nodes)-1
  inp=fid(C.get(r));neg=len(nodes);nodes.append(dict(op='rational_leaf',numerator=[[[0,0,0],-1]],denominator=[[[0,0,0],1]]));out=inp
  for k,shape in S.items():out=op('add',out,op('mul',neg,op('mul',fid(O.get(174*k+r)),fid(shape))))
  artifact=dict(nodes=nodes,output=out,report=dict(naive_tree_clear_numerator_degree_bound=[10000]*3,naive_tree_clear_numerator_mass_bits_bound=100000))
  artifact['representative']=r;artifact['leaf_bindings']=[dict(node=i,fraction_id=None if key=='zero' else key) for key,i in refs.items()];artifact['negative_unit_node']=neg;artifacts.append(artifact)
  checked=replay(artifact);checked.update(representative=r,input_fraction=C.get(r),output_fractions=[O.get(174*k+r) for k in range(6)])
  reports.append(checked)
  if r==a.lean_representative or a.all_lean:
   ns=f'JonesRec.Skein.K811PhysicalOffset1Representative{r}'
   lines=['import JonesRec.Skein.K811PhysicalOffset1Classes',f'namespace {ns}','open K811PhysicalOffset1Literals','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
   for k,i in S.items():
    f=packet['literal_fraction_catalog'][i];lines.append(f'def shape{k} : Recon.RationalCircuit.Expr 3 := .mul {polynomial(f["numerator"])} (.inv {polynomial(f["denominator"])} )')
   # Keep literal Exprs verbatim so table bindings are definitional.
   expression=f'(originalInput {r})'
   for k in S:expression=f'(.add {expression} (.mul (.int (-1)) (.mul (originalOutput {k} {r}) shape{k})))'
   L=max(checked['structural_numerator_degree_bound'])+1;B=2**(checked['structural_numerator_mass_bits']+20)
   lines += [f'def output : Recon.RationalCircuit.Expr 3 := {expression}', 'def numerator : Recon.PolynomialCircuit.Expr 3 := (Recon.RationalCircuit.fraction output).1',
    'theorem cleared_numerator_zero {R : Type*} [CommRing R] (xs : Fin 3 → R) : Recon.PolynomialCircuit.eval xs numerator = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound numerator {L} {B} [{B}] 0 (by decide +kernel) xs',
    'theorem rational_output_zero {K : Type*} [Field K] (xs : Fin 3 → K) (h : Recon.RationalCircuit.Regular xs output) : Recon.RationalCircuit.eval xs output = 0 := by',
    '  have hs := (Recon.RationalCircuit.fraction_sound xs output h).1','  change Recon.RationalCircuit.eval xs output = Recon.PolynomialCircuit.eval xs numerator / _ at hs','  rw [cleared_numerator_zero, zero_div] at hs','  exact hs',
    '#print axioms cleared_numerator_zero','#print axioms rational_output_zero',f'end {ns}','']
   path=ROOT/f'lean/JonesRec/Skein/K811PhysicalOffset1Representative{r}.lean'
   if path.exists():
    if r!=14:raise FileExistsError(path)
   else:path.write_text('\n'.join(lines))
 (OUT/'skein_811_offset1_representative_scalar_dags.json').write_text(json.dumps(dict(schema='811.offset1.scalar.literal.dags.v1',packet_sha256='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff',survey_sha256='a1943f4710e60eaa7e5a9ad692cd80be41fc1e83de246345b3747e5650f92ab8',dags=artifacts),indent=2)+'\n')
 report=dict(schema='811.offset1.remaining29.scalar.literal.replay.v1',representatives=reports,exact_integer_identities_checked=len(reports),original_denominator_guards_required=True,actual_C174_source_transport_proved=False,ann_all_proved=False)
 path=OUT/'skein_811_offset1_representative_scalar_readback.json';path.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(representatives=len(reports),max_degree=max(max(c['structural_numerator_degree_bound']) for c in reports),max_mass_bits=max(c['structural_numerator_mass_bits'] for c in reports))))
if __name__=='__main__':main()
