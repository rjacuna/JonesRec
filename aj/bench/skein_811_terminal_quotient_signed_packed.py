"""Packed checked cross for terminal quotient's signed fraction alias."""
import pathlib,json,sys,re
from fractions import Fraction
from certificate_811_physical_second_primitive_top_lean import parse
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811';c=int(sys.argv[1]);m=f'K811PhysicalTerminalQuotient{c:02d}';d=json.loads((O/'actual_physical_e0_second_terminal_coefficient12_common.json').read_text());r=next(x for x in d['original_role_sums36']if x['column']==c and x['role']=='quotient');t=json.loads((O/'actual_physical_e0_second_terminal_coefficient12.json').read_text());role=next(x for x in t['comparisons12'][c]['signed_contracted_roles4']if x['role']=='quotient');ni,di=role['signed_numerator'],role['denominator']
def project(raw,doY):
 z={}
 for e,v in parse(raw).items():
  assert doY or e[2]==0
  ee=(e[0],e[1]+2*e[2],e[3]);z[ee]=z.get(ee,0)+v
 return {e:v for e,v in z.items()if v}
polys={'Tn':project(d['integer_polynomial_catalog'][r['target_numerator']],True),'Td':project(d['integer_polynomial_catalog'][r['target_denominator']],True),'Pn':project(t['integer_polynomial_catalog'][ni],False),'Pd':project(t['integer_polynomial_catalog'][di],False)}
def bal(xs):
 if not xs:return '(.int 0)'
 if len(xs)==1:return xs[0]
 n=len(xs)//2;return f'(.add {bal(xs[:n])} {bal(xs[n:])})'
def term(e,v):
 assert v.denominator==1
 fs=[]if v==1 else[f'(.int ({v.numerator}))']
 for i,n in enumerate(e):
  if n:fs.append(f'(.var {i})'if n==1 else f'(.pow (.var {i}) {n})')
 out=fs[0]if fs else'(.int 1)'
 for x in fs[1:]:out=f'(.mul {out} {x})'
 return out
def circ(p):
 ts=[term(e,v)for e,v in sorted(p.items())];return bal([bal(ts[i:i+16])for i in range(0,len(ts),16)])
mass=lambda p:sum(abs(v.numerator)for v in p.values());deg=lambda p,i:max((e[i]for e in p),default=0);L=1+max(deg(polys[a],i)+deg(polys[b],i)for a,b in [('Tn','Pd'),('Pn','Td')]for i in range(3));B=2**((mass(polys['Tn'])*mass(polys['Pd'])+mass(polys['Pn'])*mass(polys['Td'])).bit_length()+20)
p=R/f'lean/JonesRec/Skein/{m}.lean';s=p.read_text();a=s.index('theorem signed_source_role');z=s.index('  simp only [',a);end=s.index('#print axioms signed_source_role',z);defs=re.search(r'simp only \[(.*)\] <;> ring',s[z:end])[1].split(',');defs=[x for x in defs if not x.startswith('K811PhysicalTerminalBalances.p')and not x.startswith('Recon.')and not x.startswith('Matrix.')]
lines=[f'import JonesRec.Skein.{m}Numerator',f'namespace JonesRec.Skein.{m}','noncomputable section',f'def packedtargetD : Recon.PolynomialCircuit.Expr 3 := {circ(polys["Td"])}',f'def packedSignedCross : Recon.PolynomialCircuit.Expr 3 := .add (.mul packedtargetN K811PhysicalTerminalBalances.p{di}) (.mul (.int (-1)) (.mul K811PhysicalTerminalBalances.p{ni} packedtargetD))',f'theorem packedSignedCross_zero {{K : Type*}} [CommRing K] (xs : Fin 3 → K) : Recon.PolynomialCircuit.eval xs packedSignedCross = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound packedSignedCross {L} {B} [{B}] 0 (by decide +kernel) xs','#print axioms packedSignedCross_zero',f'theorem signed_cross {{K : Type*}} [Field K] [Algebra ℚ K] (v N Z : K) : (targetN v N (N^2) Z)*Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p{di} = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p{ni}*(targetD v N (N^2) Z) := by','  apply sub_eq_zero.mp','  simpa only [packedSignedCross,packedtargetN,packedtargetD,'+','.join(defs)+',Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Int.cast_neg,Int.cast_one,Int.cast_ofNat,Int.cast_zero,neg_one_mul,sub_eq_add_neg] using packedSignedCross_zero ![v,N,Z]','#print axioms signed_cross','end',f'end JonesRec.Skein.{m}'];p.with_name(m+'SignedCross.lean').write_text('\n'.join(lines)+'\n');p.write_text('import JonesRec.Skein.'+m+'SignedCross\n'+s[:z]+'  exact signed_cross v N Z\n'+s[end:]);print(dict(L=L,base_bits=B.bit_length()))
