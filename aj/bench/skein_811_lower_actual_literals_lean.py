"""Actual F14/matrix-to-literal lower32 binding using checked shared fractions."""
import json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def main():
 data=json.loads((ROOT/'out/qholo/skein_811_lower_shared_denominator_diagnostic.json').read_text());source=(ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveData811.lean').read_text()
 modelSource=(ROOT/'lean/JonesRec/Skein/K811PhysicalColorLowerMatrix.lean').read_text()
 models=re.search(r'def lowerModel .*? := !\[(.*?)\]\n',modelSource).group(1).split(',')
 if len(models)!=32:raise ValueError('actual lower model width drift')
 lines=['import JonesRec.Skein.K811PhysicalColorLowerSharedFractions','import JonesRec.Skein.K811PhysicalColorLowerMatrix','namespace JonesRec.Skein.K811PhysicalColorLowerActualLiterals','open K811PhysicalColorLowerSharedPolynomial K811PhysicalColorLowerSharedFractions K811PhysicalColorLowerCoefficients K811PhysicalColorLowerDomain K811PhysicalColorLowerMatrix','open K811PhysicalOffset1Literals Holonomic.PhysicalSecondPrimitiveData811 Holonomic.PhysicalCoupledRow174811','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K']
 E=lambda x:f'(Recon.PolynomialCircuit.eval ![v,N,Z] {x})'
 def parts(name):return re.findall(r'^def ('+name+r'part\d+) ',source,re.M)
 F=[[0,1],[3,4],[5,6],[7,8,9],[10,11],[12,13,14],[15,16],[17,18],[19,20],[21,22,23],[12,24,25],[26,27,28],[29,30],[31,32,33]]
 specs={0:[],2:[(0,-1,'one')],4:[(4,1,'one')],6:[(1,-1,'one'),(5,1,'one')],8:[(2,-1,'one'),(4,-1,'mixed')],10:[(3,-1,'one'),(5,-1,'mixed')],14:[(6,-1,'one')],18:[(7,-1,'one'),(10,1,'one')],22:[(8,-1,'one'),(11,1,'negself')],26:[(9,-1,'one'),(10,-1,'mixed'),(11,-1,'selftop')],28:[(12,-1,'one')],30:[(13,-1,'one')]}
 extra={'one':('1','1','1',[]),'mixed':('v^4*N^2','v^6*N^4-1','Holonomic.SecondSourceLower811.mixedFactor v N',['Holonomic.SecondSourceLower811.mixedFactor']),'negself':('v^6*N^4-1','v^2*N^2*(v^4*N^2-1)','-Holonomic.SecondSourceLower811.selfClosedFactor v N',['Holonomic.SecondSourceLower811.selfClosedFactor']),'selftop':('v^2','v^4*N^2-1','Holonomic.SecondSourceLower811.selfTopFactor v N',['Holonomic.SecondSourceLower811.selfTopFactor'])}
 for r in data['relations']:
  j=r['lower_slot'];termSpecs=[(i,sg,ex) for f,sg,ex in specs[j] for i in F[f]]
  for k,t in enumerate(r['terms']):
   if 'coefficient' in t:
    c,sg,ex=termSpecs[k];assert c==t['coefficient'] and sg==t['sign'];en,ed,ev,unfold=extra[ex];right=f'({sg} : K)*originalCoefficient{c} v N 1 Z*({ev})'
    lines += [f'theorem term_binding{j}_{k} (v N Z : K) : {E(f"numerator{j}_{k}")}/{E(f"denominator{j}_{k}")} = {right} := by',f'  have hn : {E(f"numerator{j}_{k}")} = ({sg} : K)*coefficientNumerator{c} v N 1 Z*({en}) := by',f'    simp only [numerator{j}_{k},Recon.PolynomialCircuit.eval,coefficientNumerator{c}'+''.join(','+x for x in parts(f'coefficientNumerator{c}'))+',Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring',f'  have hd : {E(f"denominator{j}_{k}")} = coefficientDenominator{c} v N 1 Z*({ed}) := by',f'    simp only [denominator{j}_{k},Recon.PolynomialCircuit.eval,coefficientDenominator{c}'+''.join(','+x for x in parts(f'coefficientDenominator{c}'))+',Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring','  rw [hn,hd]',f'  simp only [originalCoefficient{c}'+''.join(','+x for x in unfold)+',div_eq_mul_inv,mul_inv_rev]', '  ring']
   else:
    fid=t['literal_fraction'];lines += [f'theorem term_binding{j}_{k} (v N Z : K) : {E(f"numerator{j}_{k}")}/{E(f"denominator{j}_{k}")} = -Recon.RationalCircuit.eval ![v,N,Z] fraction{fid} := by',f'  have hn : {E(f"numerator{j}_{k}")} = -Recon.RationalCircuit.eval ![v,N,Z] numerator{fid} := by',f'    simp only [numerator{j}_{k},K811PhysicalOffset1Literals.numerator{fid},Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring',f'  have hd : {E(f"denominator{j}_{k}")} = Recon.RationalCircuit.eval ![v,N,Z] denominator{fid} := by',f'    simp only [denominator{j}_{k},K811PhysicalOffset1Literals.denominator{fid},Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring','  rw [hn,hd]',f'  simp only [fraction{fid},Recon.RationalCircuit.eval,div_eq_mul_inv]', '  ring']
   lines.append(f'#print axioms term_binding{j}_{k}')
  lines += [f'theorem lower_literal{j} (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z {j} = Recon.RationalCircuit.eval ![v,N,Z] (originalInput {130+j}) := by',f'  have hz := fraction_sum_zero{j} v N Z h']
  if r['terms']:lines.append('  rw ['+','.join(f'term_binding{j}_{k}' for k in range(len(r['terms'])))+'] at hz')
  fid=r['literal_fraction']
  if fid is not None:lines += [f'  have hi : originalInput {130+j} = fraction{fid} := rfl','  rw [hi]']
  else:lines += [f'  have hi : originalInput {130+j} = .int 0 := rfl','  rw [hi]','  simp only [Recon.RationalCircuit.eval,Int.cast_zero]']
  rhs=f'Recon.RationalCircuit.eval ![v,N,Z] fraction{fid}' if fid is not None else '0'
  lines += ['  apply sub_eq_zero.mp',f'  change ({models[j]}) - ({rhs}) = 0','  convert hz using 1', '  simp only ['+','.join('originalPrimitive'+str(i)+',primitiveNumerator'+str(i)+',primitiveDenominator'+str(i) for i in range(14))+',originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]','  ring',f'#print axioms lower_literal{j}']
 lines+=['end','end JonesRec.Skein.K811PhysicalColorLowerActualLiterals'];p=ROOT/'lean/JonesRec/Skein/K811PhysicalColorLowerActualLiterals.lean';p.write_text('\n'.join(lines)+'\n');print(p)
if __name__=='__main__':main()
