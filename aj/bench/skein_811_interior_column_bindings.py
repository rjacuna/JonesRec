"""Kernel-bind sparse models to actual finite contractions by literal addresses.
The `change` step is a definitional kernel check of every original matrix
projection; ring only proves the subsequent finite additive grouping.
"""
import pathlib,argparse,json,re,hashlib
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--column',type=int,required=True);j=ap.parse_args().column;assert type(j)==int and 0<=j<44
 p=O/'actual_physical_e0_second_primitive_source_schema.json';assert hashlib.sha256(p.read_bytes()).hexdigest()=='92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d';s=json.loads(p.read_text());qmap=dict(s['original_Cq130_sparse94']);bm={r[0]:r for r in s['selected_B130_source44_shape_pointers94']}
 rows=[2,3,6,7,8,9,10,11,12,13,14,15,18,19,22,23,26,27,28,29,30,31,32,33,34,35,38,39,40,41,42,43];fm=dict(s['original_F44_sparse32'])
 md=(R/'lean/JonesRec/Holonomic/PhysicalSecondSelectedM811/Data.lean').read_text();mm={}
 for row in rows:
  text=re.search(r'def rowIds'+f'{row:02d}'+r'.*:= !\[(.*?)\]',md)[1];mm[row]=[None if t.strip()=='none' else int(re.search(r'some (\d+)',t)[1]) for t in text.split(',')]
 model=(R/'lean/JonesRec/Skein/K811PhysicalInteriorModel.lean').read_text()
 def rhs(name):return re.search(r'def '+name+r'.*:= !\[(.*?)\]',model)[1].split(',')[j]
 def total(ts):
  z='0'
  for t in reversed(ts):z=f'({t} + {z})'
  return z
 keeptext=(R/'lean/JonesRec/Holonomic/ThirdSourceMoments811.lean').read_text();keep=[int(x) for x in re.search(r'def originalKeep130.*:= !\[(.*?)\]',keeptext,re.S)[1].split(',')];assert len(keep)==130
 for i,row in bm.items():assert (keep[i]//44,keep[i]%44)==(row[2],row[1])
 moment=[]
 for i in range(130):
  q=f'q{qmap[i]} v N Z' if i in qmap else '0';shape=f'literalShape v N Y {keep[i]//44}' if keep[i]%44==j else '0';moment.append(f'({q}) * ({shape})')
 flux=[f'(Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive{fm[r]} v N T Z) * ('+(f'value{mm[r][j]} v N Y Z' if mm[r][j] is not None else '0')+')' for r in rows]
 ns=f'JonesRec.Skein.K811PhysicalInteriorColumn{j:02d}';lines=['import JonesRec.Skein.K811PhysicalInteriorModel',f'namespace {ns}','open K811PhysicalInteriorModel K811PhysicalOriginalFluxTransport','open Holonomic.ThirdSourceMoments811 Holonomic.PhysicalSecondPrimitiveData811','open Holonomic.PhysicalSecondSelectedM811.Assembly','open Holonomic.PhysicalSecondSelectedM811.Data','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]',f'theorem moment_column (v N Y Z : K) : Matrix.vecMul (K811PhysicalColorRowLiterals.literalQuotient130 v N Z) (selectedMatrix130 v N Y) {j} = momentSparse44 v N Y Z {j} := by','  rw [actual_quotient_vector]','  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_succ]',f'  change {total(moment)} = {rhs("momentSparse44")}','  ring','#print axioms moment_column',f'theorem flux_column (v N T Y Z : K) : Matrix.vecMul (originalFlux32 v N T Z) (selectedMatrix v N Y Z) {j} = fluxSparse44 v N T Y Z {j} := by','  rw [originalFlux32_eq]','  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_succ]',f'  change {total(flux)} = {rhs("fluxSparse44")}','  ring','#print axioms flux_column','end',f'end {ns}'];p=R/f'lean/JonesRec/Skein/K811PhysicalInteriorColumn{j:02d}.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
