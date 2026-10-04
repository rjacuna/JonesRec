"""Exact55-address born row assembly from checked scalar aliases."""
from pathlib import Path
R=Path(__file__).resolve().parents[2];p=R/'lean/JonesRec/Skein/K811E0BornLiteralAliases811.lean';assert not p.exists()
L=['import JonesRec.Skein.K811E0BornScalarAliases811','namespace JonesRec.Skein.K811E0BornLiteralAliases811','open K811E0WholeLiteral811 K811PhysicalOffset1Literals K811ActualBornMoments811 K811E0BornScalarAliases811','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 0','set_option maxRecDepth 100000','theorem born55_alias (v N : K) (hv : v≠0) (hN : N≠0)','    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) (r : Fin 55) :','    Recon.RationalCircuit.eval ![v,N,1] (bornExpr r) = row55 v N r := by','  fin_cases r']
for r in range(55):
 bank,col=divmod(r,11)
 if bank not in [0,2] or col in [6,9]:L+=['  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,','      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,','      Recon.RationalCircuit.eval]'];continue
 proto=0 if col in [0,2,4,7] else 10 if col==10 else 1
 mode='constant'if bank==0 else'pole';i={(0,0):106,(0,1):34,(0,10):107,(2,0):34,(2,1):63,(2,10):108}[(bank,proto)]
 L +=[f'  · change Recon.RationalCircuit.eval ![v,N,1] fraction{i} = {mode}Coefficient v N {proto}',f'    exact {mode}{proto}_literal v N hv hN hT hC']
L+=['#print axioms born55_alias','end','end JonesRec.Skein.K811E0BornLiteralAliases811'];p.write_text('\n'.join(L)+'\n')
