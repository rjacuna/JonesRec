"""Bind local08 certificate leaves to genuine source/shape/matrix coefficients."""
import pathlib,re
R=pathlib.Path(__file__).resolve().parents[2]
ns='K811PhysicalSecondLocal08Data811';src=(R/f'lean/JonesRec/Skein/{ns}.lean').read_text()
def ps(ids):
 names=[]
 for i in ids:
  names.append(f'{ns}.p{i}');names += [ns+'.'+x for x in re.findall(r'^def (p'+str(i)+r'part\d+) ',src,re.M)]
 return ','.join(names)
lines=['import JonesRec.Skein.K811PhysicalSecondLocal08Assembly811','import JonesRec.Holonomic.PhysicalSecondPrimitiveData811','import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings','import JonesRec.Holonomic.ThirdSourceMoments811','namespace JonesRec.Skein.K811PhysicalLocal08SourceAliases','open K811PhysicalSecondLocal08Data811 Holonomic.PhysicalSecondPrimitiveData811','open Holonomic.ThirdSourceMoments811','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]']
for node,coef,poly in [(12,5,[35,36]),(16,6,[38,39]),(20,2,[1])]:
 lines += [f'theorem coefficient{coef}_alias (v N Y Z : K) : originalNode{node} v N Y Z = originalCoefficient{coef} v N Y Z := by',f'  simp only [originalNode{node},originalCoefficient{coef},coefficientNumerator{coef},coefficientDenominator{coef},{ps(poly)}]', '  all_goals (congr 1 <;> ring)',f'#print axioms coefficient{coef}_alias']
for node,shift in [(34,False),(23,True)]:
 ids=[0,13,14,15,17,18,19,21,22,23] if shift else[0,26,27,28,29,30,31,32,33,34]
 lines += [f'theorem primitive_{"shifted" if shift else "old"}_alias (v N Y Z : K) : originalNode{node} v N Y Z = originalPrimitive2 v N {"(v^2*Y)" if shift else "Y"} Z := by',f'  simp only ['+','.join('originalNode'+str(i) for i in ids)+',coefficient5_alias,coefficient6_alias,coefficient2_alias,originalPrimitive2,primitiveNumerator2,primitiveDenominator2]', '  simp only [originalCoefficient5,originalCoefficient6,originalCoefficient2,coefficientNumerator5,coefficientDenominator5,coefficientNumerator6,coefficientDenominator6,coefficientNumerator2,coefficientDenominator2]', '  ring',f'#print axioms primitive_{"shifted" if shift else "old"}_alias']
for node,shape,poly in [(4,1,[8,9]),(7,2,[18,19]),(10,3,[28,29])]:
 lines += [f'theorem shape{shape}_alias (v N Y Z : K) : originalNode{node} v N Y Z = literalShape v N Y {shape} := by',f'  simp only [originalNode{node},literalShape,literalNumerator,literalDenominator,Matrix.cons_val,{ps(poly)}]', '  all_goals (congr 1 <;> ring)',f'#print axioms shape{shape}_alias']
lines += ['theorem matrix_alias (v N Y Z : K) (h : Holonomic.PhysicalSecondSelectedM811.Data.Regular v N Y Z) : originalNode24 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.named12 v N Y Z := by','  have hx : originalNode24 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.value11 v N Y Z := by',f'    simp only [originalNode24,{ps([51,52])},Holonomic.PhysicalSecondSelectedM811.Data.value11,Holonomic.PhysicalSecondSelectedM811.Data.numerator11,Holonomic.PhysicalSecondSelectedM811.Data.denominator11]','  rw [hx]','  exact Holonomic.PhysicalSecondSelectedM811.Bindings.binding12 v N Y Z h','#print axioms matrix_alias','end','end JonesRec.Skein.K811PhysicalLocal08SourceAliases']
p=R/'lean/JonesRec/Skein/K811PhysicalLocal08SourceAliases.lean';p.write_text('\n'.join(lines)+'\n');print(p)
