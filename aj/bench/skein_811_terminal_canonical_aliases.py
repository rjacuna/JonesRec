"""Bind canonical upper12 coefficients to the checked terminal balance operands.
Polynomial numerator and denominator equality separately, without division guards.
"""
import pathlib,json,re,hashlib
R=pathlib.Path(__file__).resolve().parents[2]
def main():
 p=R/'out/holonomic_source/parallel_811/actual_physical_e0_second_terminal_coefficient12.json';assert hashlib.sha256(p.read_bytes()).hexdigest()=='02c5cf2df8776d3ed61a4ef0f822aeb305761f04c2cafe6a94723a7857e78b0c';d=json.loads(p.read_text());s=(R/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveTopCoefficients811/Data.lean').read_text();ns='Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data'
 L=['import JonesRec.Skein.K811PhysicalTerminalBalances','import JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811', 'namespace JonesRec.Skein.K811PhysicalTerminalCanonicalFractions','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','set_option maxHeartbeats 0','set_option maxRecDepth 100000'];fr=[]
 for row in d['comparisons12']:
  j=row['column'];t=row['signed_contracted_roles4'][3];assert t['role']=='canonical_canceled_top' and t['sign']==1;n,b=t['signed_numerator'],t['denominator'];a,c=re.search(r'def targetValue'+str(j)+r' .* := poly(\d+) v N 1 Z/poly(\d+) v N 1 Z',s).groups();frac=f'Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p{n} / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p{b}';fr.append(frac)
  names=[ns+'.targetValue'+str(j)]+[ns+'.poly'+i for i in [a,c]]+[ns+'.'+x for i in [a,c] for x in re.findall(r'^def (poly'+i+r'part\d+) ',s,re.M)]
  L +=[f'theorem coefficient{j} (v N Z : K) : {ns}.targetValue{j} v N Z = {frac} := by',f'  unfold {ns}.targetValue{j}','  congr 1',f'  all_goals simp only [{",".join(names[1:])},K811PhysicalTerminalBalances.p{n},K811PhysicalTerminalBalances.p{b},Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring',f'#print axioms coefficient{j}']
 L +=['def fractions12 (v N Z : K) : Fin 12 → K := !['+','.join(fr)+']',f'theorem vector_binding (v N Z : K) : Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12 v N Z = fractions12 v N Z := by','  funext j','  fin_cases j']
 for j in range(12):L +=[f'  · change {ns}.targetValue{j} v N Z = {fr[j]}',f'    exact coefficient{j} v N Z']
 L +=['#print axioms vector_binding','end','end JonesRec.Skein.K811PhysicalTerminalCanonicalFractions'];p=R/'lean/JonesRec/Skein/K811PhysicalTerminalCanonicalFractions.lean';p.write_text('\n'.join(L)+'\n');print(p)
if __name__=='__main__':main()
