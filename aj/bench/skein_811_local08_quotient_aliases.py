"""Kernel aliases between local08 immutable quotient leaves and literal C174 entries."""
import pathlib,re
R=pathlib.Path(__file__).resolve().parents[2];ns='K811PhysicalSecondLocal08Data811';src=(R/f'lean/JonesRec/Skein/{ns}.lean').read_text()
lines=['import JonesRec.Skein.K811PhysicalSecondLocal08Data811','import JonesRec.Skein.K811PhysicalColorRowLiterals','namespace JonesRec.Skein.K811PhysicalLocal08QuotientAliases','open K811PhysicalSecondLocal08Data811 K811PhysicalOffset1Literals K811PhysicalColorRowLiterals','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]']
for node,poly,fid,addr in [(3,[5,6],1,18),(6,[15,16],6,62),(9,[25,26],13,94)]:
 names=[]
 for i in poly:names += [f'p{i}']+re.findall(r'^def (p'+str(i)+r'part\d+) ',src,re.M)
 lines += [f'theorem quotient{addr}_alias (v N Y Z : K) : originalNode{node} v N Y Z = literalQuotient130 v N Z {addr} := by',f'  change originalNode{node} v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] fraction{fid}',f'  simp only [originalNode{node},'+','.join(names)+f',fraction{fid},numerator{fid},denominator{fid},Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]', '  congr 1 <;> first | ring | (congr 1 <;> ring)',f'#print axioms quotient{addr}_alias']
lines+=['end','end JonesRec.Skein.K811PhysicalLocal08QuotientAliases'];p=R/'lean/JonesRec/Skein/K811PhysicalLocal08QuotientAliases.lean';p.write_text('\n'.join(lines)+'\n');print(p)
