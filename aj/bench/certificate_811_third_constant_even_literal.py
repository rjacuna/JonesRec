"""Exact constant-even recipe bindings, retained original row ordering."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
 p=OUT/'actual_integrated_third_core_eliminator_families.json';h=hashlib.sha256(p.read_bytes()).hexdigest()
 if h!='b5bc2bee947bd0fc87916336fce5b3e5cb35d969b64b4bcf749f3e5d2ad9036a':raise ArithmeticError('immutable bank changed')
 x=json.loads(p.read_text());base=x['rows'][1]['coordinates'][0];families=[]
 for r,c,sel,zr in [(1,0,[0,5,27],2),(5,8,[2,13,33],10),(6,8,[2,13,33],12)]:
  rec=x['rows'][r]['coordinates'][c]
  if any(rec[k]!=base[k] for k in ['selected_recipe','linear_recipe','zero_recipe','target']):raise ArithmeticError('recipe differs')
  if [dict(x['rows'][r]['selected'])[i] for i in sel]!=[a[0] for a in rec['selected_recipe']]:raise ArithmeticError('selected ordering')
  if dict(x['rows'][r]['zero'])[zr]!=rec['zero_recipe'][0][0]:raise ArithmeticError('zero ordering')
  families.append(dict(row=r,column=c,selected_rows=sel,zero_row=zr))
 def poly(ts):
  out=[]
  for ex,c in ts:
   fs=[] if int(c)==1 else [f'({int(c)})']
   fs += [a if k==1 else f'{a}^{k}' for a,k in zip(['v','N','Z'],ex) if k]
   out.append('*'.join(fs) or '1')
  return '('+' + '.join(out)+')' if out else '(0)'
 ns='JonesRec.Holonomic.ThirdSourceTensorConstantEvenLiteral811'
 ls=['import JonesRec.Holonomic.ThirdSourceTensorConstantEven811',f'namespace {ns}','open ThirdSourceTensorConstantEven811 ThirdSourceTensorR1C1Actual811','noncomputable section','variable {K : Type*} [Field K]']
 for role,i,a in [('selected',0,'coefficientConstant'),('selected',5,'selectedCoefficient6'),('selected',27,'coefficientSelf'),('zero',2,'zeroCoefficient2')]:
  co=dict(x['rows'][1][role])[i];name='literal_'+a
  ls += [f'def {name} (v N Z : K) : K := {poly(co["numerator"])}/{poly(co["denominator"])}',f'theorem {name}_binding (v N Z : K) : {name} v N Z = {a} v N Z := by',f'  unfold {name} {a}'+(' zeroCoefficient2' if a=='coefficientConstant' else ''),'  try rw [div_div]','  congr 1 <;> ring']
 ls += ['def zeroRow : Fin 3 → Fin 22 := ![2,10,12]','def targetColumn : Fin 3 → Fin 22 := ![0,8,8]','def selectedRow0 : Fin 3 → Fin 65 := ![0,2,2]','def selectedRow1 : Fin 3 → Fin 65 := ![5,13,13]','def selectedRow2 : Fin 3 → Fin 65 := ![27,33,33]', 'theorem original_family_balance (family : Fin 3) (v N Y Z : K)', '    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)', '    (hMoment : ThirdSourceMoments811.Regular v N Y)', '    (hColor1 : v^2*N^2-1 ≠ 0) :', '    literal_coefficientConstant v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow0 family) (targetColumn family) +', '      literal_selectedCoefficient6 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow1 family) (targetColumn family) +', '      literal_coefficientSelf v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow2 family) (targetColumn family) +', '      literal_zeroCoefficient2 v N Z * ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z (zeroRow family) (targetColumn family) = 0 := by', '  rw [literal_coefficientConstant_binding,literal_selectedCoefficient6_binding,literal_coefficientSelf_binding,literal_zeroCoefficient2_binding]', '  fin_cases family <;> exact actual_coefficient1_0 v N Y Z hOuter hMoment hColor1', '#print axioms original_family_balance', 'end',f'end {ns}']
 dest=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorConstantEvenLiteral811.lean';dest.write_text('\n'.join(ls)+'\n')
 report=dict(source_sha256=h,families=families,recipes_identical=True,source_path=str(dest),lean_sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),kernel_checked=False,ann_all_proved=False)
 (OUT/'actual_integrated_third_constant_even_literal_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
