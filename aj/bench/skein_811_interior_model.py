"""Build sparse source coefficient models from immutable e0 address banks."""
import pathlib,json,hashlib,re
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811'
def balanced(xs):
 if not xs:return '(0 : K)'
 if len(xs)==1:return xs[0]
 n=len(xs)//2;return '('+balanced(xs[:n])+'+'+balanced(xs[n:])+')'
def main():
 sp=O/'actual_physical_e0_second_primitive_source_schema.json';assert hashlib.sha256(sp.read_bytes()).hexdigest()=='92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d';s=json.loads(sp.read_text());mp=O/'actual_physical_e0_second_local_classes_manifest.json';assert hashlib.sha256(mp.read_bytes()).hexdigest()=='8493370960e44b23da499b3f566365f68c1e9eac1ece26c4281387ddd7dd717b';m=json.loads(mp.read_text());q=dict(s['original_Cq130_sparse94']);matrix=s['selected_original_M2_sparse86'];fmap={f:i for i,f in enumerate(sorted({z['fraction_id'] for z in matrix}))}
 Fids=[None,None,0,0,None,None,1,1,2,2,3,3,4,4,5,5,None,None,6,6,None,None,7,7,None,None,8,8,2,2,9,9,4,4,10,10,None,None,11,11,12,12,13,13]
 lines=['import JonesRec.Skein.K811PhysicalColorRowLiterals','import JonesRec.Skein.K811PhysicalFirstRow44','import JonesRec.Skein.K811PhysicalOriginalFluxTransport','namespace JonesRec.Skein.K811PhysicalInteriorModel','open K811PhysicalColorRowLiterals K811PhysicalOffset1Literals','open K811PhysicalFirstCompactAliases K811PhysicalFirstRow44','open Holonomic.PhysicalSecondPrimitiveData811','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]']
 for fid in sorted(set(q.values())):lines +=[f'def q{fid} (v N Z : K) : K := Recon.RationalCircuit.eval ![v,N,Z] fraction{fid}']
 lines +=['def quotientVector130 (v N Z : K) : Fin 130 → K := !['+','.join(f'q{q[i]} v N Z' if i in q else '0' for i in range(130))+']','theorem actual_quotient_vector (v N Z : K) : literalQuotient130 v N Z = quotientVector130 v N Z := by','  funext i','  fin_cases i <;> first | rfl | norm_num [literalQuotient130,originalInput,decode,inputCode,literalFraction,Recon.RationalCircuit.eval,quotientVector130]','#print axioms actual_quotient_vector']
 mom=[[] for _ in range(44)];flux=[[] for _ in range(44)]
 for row,col,shape,ambient in s['selected_B130_source44_shape_pointers94']:
  assert row in q;mom[col].append(f'(q{q[row]} v N Z*Holonomic.ThirdSourceMoments811.literalShape v N Y {shape})')
 for entry in matrix:
  row,col,fid=entry['row'],entry['column'],entry['fraction_id'];assert Fids[row] is not None;flux[col].append(f'(originalPrimitive{Fids[row]} v N T Z*Holonomic.PhysicalSecondSelectedM811.Data.value{fmap[fid]} v N Y Z)')
 lines +=['def momentSparse44 (v N Y Z : K) : Fin 44 → K := !['+','.join(balanced(x) for x in mom)+']','def fluxSparse44 (v N T Y Z : K) : Fin 44 → K := !['+','.join(balanced(x) for x in flux)+']','def residual44 (v N Y Z : K) (j : Fin 44) : K := momentSparse44 v N Y Z j+fluxSparse44 v N (v^2*Y) Y Z j-originalPrimitiveRow v N Y Z j-literalFirst44 v N Y Z j']
 cf=(R/'lean/JonesRec/Skein/K811PhysicalFirstCompactAliases.lean').read_text()
 for entry in m['classes17']:
  rep=entry['representative'];cp=pathlib.Path(entry['certificate']['path']);assert hashlib.sha256(cp.read_bytes()).hexdigest()==entry['certificate']['sha256'];a=json.loads(cp.read_text());terms=[]
  for t in a['signed_final_terms']:
   sign=t['sign'];role=t['role']
   if role=='Cq_times_original_B':expr=f'q{q[t["quotient_row"]]} v N Z*Holonomic.ThirdSourceMoments811.literalShape v N Y {t["shape_index"]}'
   elif role=='shifted_F_times_original_M2':expr=f'originalPrimitive{t["F_catalog_id"]} v N (v^2*Y) Z*Holonomic.PhysicalSecondSelectedM811.Data.value{fmap[t["M_fraction_id"]]} v N Y Z'
   elif role=='negative_original_F':expr=f'originalPrimitive{t["F_catalog_id"]} v N Y Z'
   elif role=='negative_compact_actual_first_C44':
    n=next(n for n in a['rational_circuit_nodes'] if n['id']==t['node'])
    if n['kind']=='integer':
     assert n['value']==0;terms.append('(0 : K)');continue
    kind=int(re.search(r'comparisons3\[(\d+)\]',n['source_pointer']['key'])[1]);expr=f'compact{kind} v N Y Z'
   elif role=='zero':expr='0'
   else:raise AssertionError(role)
   terms.append(('(' if sign==1 else '-(')+expr+')')
  lines +=[f'def classResidual{rep:02d} (v N Y Z : K) : K := {balanced(terms)}']
 lines +=['end','end JonesRec.Skein.K811PhysicalInteriorModel'];p=R/'lean/JonesRec/Skein/K811PhysicalInteriorModel.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
