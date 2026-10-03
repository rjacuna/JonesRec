"""Kernel polynomial replay of the actual upper model's shared denominator diagnostic."""
import hashlib,json,math
from pathlib import Path
from skein_811_offset1_literal_lean_export import polynomial
ROOT=Path(__file__).resolve().parents[2]
def main():
 p=ROOT/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json';b=p.read_bytes()
 if not json.loads(b)['all12_exact_polynomial_zeros']:raise ValueError('diagnostic incomplete')
 data=json.loads(b);lines=['import JonesRec.Recon.RationalCircuit','namespace JonesRec.Skein.K811PhysicalColorUpperSharedPolynomial','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
 def mass(rows):
  assert all(d=='1' for e,n,d in rows)
  return sum(abs(int(n)) for e,n,d in rows)
 def degree(rows):return [max((e[i] for e,n,d in rows),default=0) for i in range(3)]
 for r in data['relations']:
  j=r['upper_slot'];common=r['common_denominator'];lines.append(f'def common{j} : Recon.PolynomialCircuit.Expr 3 := {polynomial(common)}');expr='(.int 0)';totalmass=0;totaldeg=[0,0,0]
  for i,t in enumerate(r['terms']):
   n,d,m=[t[k] for k in ['original_numerator','original_denominator','common_multiplier']]
   for name,rows in [('numerator',n),('denominator',d),('multiplier',m)]:lines.append(f'def {name}{j}_{i} : Recon.PolynomialCircuit.Expr 3 := {polynomial(rows)}')
   diff=f'(.add (.mul denominator{j}_{i} multiplier{j}_{i}) (.mul (.int (-1)) common{j}))';check=f'clearing{j}_{i}';lines.append(f'def {check} : Recon.PolynomialCircuit.Expr 3 := {diff}')
   deg=[a+b for a,b in zip(degree(d),degree(m))];L=1+max(deg+degree(common));B=2**((mass(d)*mass(m)+mass(common)).bit_length()+20)
   lines += [f'theorem {check}_zero {{R : Type*}} [CommRing R] (xs : Fin 3 → R) : Recon.PolynomialCircuit.eval xs {check} = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound {check} {L} {B} [{B}] 0 (by decide +kernel) xs',f'#print axioms {check}_zero']
   expr=f'(.add {expr} (.mul numerator{j}_{i} multiplier{j}_{i}))';totalmass+=mass(n)*mass(m);totaldeg=[max(x,a+b) for x,a,b in zip(totaldeg,degree(n),degree(m))]
  name=f'combined{j}';lines.append(f'def {name} : Recon.PolynomialCircuit.Expr 3 := {expr}');L=1+max(totaldeg);B=2**(totalmass.bit_length()+20)
  lines += [f'theorem {name}_zero {{R : Type*}} [CommRing R] (xs : Fin 3 → R) : Recon.PolynomialCircuit.eval xs {name} = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound {name} {L} {B} [{B}] 0 (by decide +kernel) xs',f'#print axioms {name}_zero']
 lines+=['end JonesRec.Skein.K811PhysicalColorUpperSharedPolynomial']
 dest=ROOT/'lean/JonesRec/Skein/K811PhysicalColorUpperSharedPolynomial.lean';dest.write_text('\n'.join(lines)+'\n');print(dest)
if __name__=='__main__':main()
