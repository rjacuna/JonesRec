"""Generate six exact born coefficient aliases, preserving original denominator factors."""
from pathlib import Path
R=Path(__file__).resolve().parents[2];p=R/'lean/JonesRec/Skein/K811E0BornScalarAliases811.lean'
assert not p.exists()
L=['import JonesRec.Skein.K811E0WholeLiteral811','namespace JonesRec.Skein.K811E0BornScalarAliases811','open K811E0WholeLiteral811 K811PhysicalOffset1Literals K811ActualBornMoments811 K811WeightedBornMoment811','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
factors={34:'v^13*N^8*(v^4*N^2-1)',63:'v^17*N^10*(v^4*N^2-1)',106:'v^9*N^6*(v^4*N^2-1)*(v^6*N^4-1)',107:'v^4*N^2*(v^4*N^2-1)*(v^6*N^4-1)^2',108:'v^8*N^4*(v^4*N^2-1)*(v^6*N^4-1)'}
for i,f in factors.items():
 L += [f'theorem denominator{i}_factor (v N : K) :',f'    Recon.RationalCircuit.eval ![v,N,1] denominator{i} = {f} := by',f'  simp [denominator{i},Recon.RationalCircuit.eval]', '  ring']
for name,i,mode,idx in [('constant0',106,'constant',0),('constant1',34,'constant',1),('constant10',107,'constant',10),('pole0',34,'pole',0),('pole1',63,'pole',1),('pole10',108,'pole',10)]:
 L += [f'theorem {name}_literal (v N : K) (hv : v≠0) (hN : N≠0)', '    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :',f'    Recon.RationalCircuit.eval ![v,N,1] fraction{i} = {mode}Coefficient v N {idx} := by',f'  simp only [fraction{i},Recon.RationalCircuit.eval]',f'  rw [denominator{i}_factor]',f'  simp [numerator{i},Recon.RationalCircuit.eval,{mode}Coefficient,coreCoefficient,', '    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,', '    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,', '    Holonomic.FirstAxisColorOne811.pole]', '  field_simp [hv,hN,hT,hC] <;> ring']
L += [f'#print axioms {x}_literal' for x in ['constant0','constant1','constant10','pole0','pole1','pole10']]+['end','end JonesRec.Skein.K811E0BornScalarAliases811']
p.write_text('\n'.join(L)+'\n')
