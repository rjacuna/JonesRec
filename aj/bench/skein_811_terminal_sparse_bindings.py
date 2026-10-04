"""Bind immutable terminal role addresses to actual finite matrix contractions.
This exports source expressions, not the unproved reduced-fraction aliases.
"""
import pathlib,json,argparse,hashlib,re
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--column',type=int,required=True);c=ap.parse_args().column;assert type(c)==int and 0<=c<12
 path=O/'actual_physical_e0_second_terminal_coefficient12.json';assert hashlib.sha256(path.read_bytes()).hexdigest()=='02c5cf2df8776d3ed61a4ef0f822aeb305761f04c2cafe6a94723a7857e78b0c'
 d=json.loads(path.read_text());schema=json.loads((O/'actual_physical_e0_second_primitive_source_schema.json').read_text());fmap=dict(schema['original_F44_sparse32']);r=d['comparisons12'][c]
 ns=f'JonesRec.Skein.K811PhysicalTerminalSparse{c:02d}'
 model=(R/'lean/JonesRec/Skein/K811PhysicalInteriorModel.lean').read_text();first=(R/'lean/JonesRec/Skein/K811PhysicalFirstRow44.lean').read_text();ed=(R/'lean/JonesRec/Holonomic/TerminalOriginalTensor811/Data.lean').read_text()
 def entries(text,name):return re.search(r'def '+name+r'.*:= !\[(.*?)\]',text)[1].split(',')
 firsts=entries(first,'literalFirst44');moments=entries(model,'momentSparse44');ets={}
 for j in range(44):
  t=entries(ed,f'originalIds{j}')[c];ets[j]=None if t=='none' else int(re.search(r'some (\d+)',t)[1])
 def total(ts):
  z='0'
  for t in reversed(ts):z=f'({t} + {z})'
  return z
 lines=['import JonesRec.Skein.K811PhysicalInteriorModel','import JonesRec.Holonomic.TerminalOriginalTensor811.Data',f'namespace {ns}','open K811PhysicalInteriorModel K811PhysicalFirstRow44 K811PhysicalFirstCompactAliases','open Holonomic.PhysicalSecondPrimitiveData811 Holonomic.ThirdSourceMoments811','open Holonomic.TerminalOriginalTensor811.Data','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]']
 for role in ['first','quotient','old_flux']:
  terms=[]
  for t in r['original_sparse_products']:
   if t['role']!=role:continue
   e=f'originalValue{t["Et_original_fraction_id"]} v N Y Z'
   if role=='first':a=firsts[t['source44_column']]
   elif role=='quotient':a=f'q{t["Cq_fraction_id"]} v N Z * literalShape v N Y {t["B_shape_id"]}'
   else:a=f'originalPrimitive{fmap[t["source44_column"]]} v N Y Z'
   terms.append(f'({a}) * ({e})')
  expr=' + '.join(terms) or '0';lines +=[f'def {role}Sparse (v N Y Z : K) : K := {expr}']
  vec={'first':'literalFirst44','quotient':'momentSparse44','old_flux':'originalPrimitiveRow'}[role]
  lhs=[]
  for j in range(44):
   a=firsts[j] if role=='first' else moments[j] if role=='quotient' else f'originalPrimitive{fmap[j]} v N Y Z' if j in fmap else '0'
   e=f'originalValue{ets[j]} v N Y Z' if ets[j] is not None else '0';lhs.append(f'({a}) * ({e})')
  lines +=[f'theorem {role}_contraction (v N Y Z : K) : Matrix.vecMul ({vec} v N Y Z) (originalMatrix v N Y Z) (⟨{c}, by decide⟩ : Fin 12) = {role}Sparse v N Y Z := by', '  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_succ]',f'  change {total(lhs)} = {expr}', '  ring',f'#print axioms {role}_contraction']
 lines +=['end',f'end {ns}'];p=R/f'lean/JonesRec/Skein/K811PhysicalTerminalSparse{c:02d}.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
