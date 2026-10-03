"""Independent sparse Fraction replay; no Sage or sequence-zero inference."""
import hashlib,json
from pathlib import Path
from fractions import Fraction
from certificate_811_lower_qbinomial_color_readback import ONE,Z,equal,radd,rmul,neg
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
 p=OUT/'actual_born_diagonal_contraction_modulo_upper2.json';raw=p.read_bytes();d=json.loads(raw);sources={}
 for s in d['sources']:
  b=Path(s['path']).read_bytes()
  if hashlib.sha256(b).hexdigest()!=s['sha256']:raise ValueError('source pin changed')
  sources[Path(s['path']).name]=json.loads(b)
 def poly(rows,role):
  out={}
  for e,a,b in rows:
   if role=='diagonal':k=(e[0],e[1]+2*e[2],0)
   elif role=='geometry':
    if any(e[2:]):raise ValueError('unexpected local variable')
    k=(e[0],e[1],0)
   elif role in ['constraint','encoded']:k=(e[0],e[1],0)
   else:raise ValueError(role)
   c=Fraction(int(a),int(b));out[k]=out.get(k,Fraction(0))+c
  return {e:c for e,c in out.items() if c}
 def pair(o,role):return poly(o['numerator'],role),poly(o['denominator'],role)
 def check(a,b,msg):
  if not equal(a,b):raise ValueError(msg)
 D=[pair(o,'encoded') for o in d['original_diagonal_row11']]
 for o in sources['actual_physical_e0_pullback_char0_recipe.json']['original_bare_born_D11_row0_pairs']:
  check(D[o['column']],pair(o,'diagonal'),'original D changed')
 geo=[[Z for _ in range(8)] for _ in range(11)]
 for o in sources['actual_integrated_second_face_source_recipe_selected_row3.json']['terminal']['original_pointwise_embedding44x16']['entries']:
  if o['row']%4==0 and o['column']%2==0:geo[o['row']//4][o['column']//2]=pair(o,'geometry')
 for i in range(11):
  for a in range(8):check(geo[i][a],pair(d['original_geometry11x8'][i][a],'encoded'),'geometry changed')
 old=sources['actual_integrated_terminal_two_first_cleared_recipe_char0.json'];G=[[Z for _ in range(8)] for _ in range(2)]
 for o in old['scalar_constraints2x8']['entries']:G[o['row']][o['column']]=pair(old['literal_fraction_catalog'][o['fraction_id']],'constraint')
 for r in range(2):
  for a in range(8):check(G[r][a],pair(d['original_constraint_rows2x8'][r][a],'encoded'),'G changed')
 multipliers=[pair(o,'encoded') for o in d['multipliers2']]
 for a in range(8):
  original=Z
  for i in range(11):original=radd(original,rmul(D[i],geo[i][a]))
  check(original,pair(d['original_contracted_row8'][a],'encoded'),'contracted row changed')
  target=pair(d['actual_target_row8'][a],'encoded')
  rhs=radd(target,radd(rmul(multipliers[0],G[0][a]),rmul(multipliers[1],G[1][a])))
  check(original,rhs,'independent contraction identity fails '+str(a))
 # Coefficient assembly only: compact gamma/prefix formulas are kernel-bound
 # separately; this replay does not re-prove their source meaning.
 result=dict(schema='born.diagonal.contraction.sparse.fraction.readback.v1',source=dict(path=str(p),sha256=hashlib.sha256(raw).hexdigest()),
  original_D_pairs=11,original_geometry_slots=88,original_G_slots=16,exact_coordinate_comparisons=8,
  independent_of_sage=True,compact_gamma_prefix_source_proof='separate committed Lean obligation',
  coefficient_kernel_complete=False,ann_all_proved=False)
 q=p.with_name(p.stem+'_independent_readback.json');q.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
if __name__=='__main__':main()
