"""Original F/Et terminal products to pinned reduced role fractions.
Every denominator is guarded on the original upper domain; no vanishing premise.
"""
import json,pathlib,re,hashlib,argparse
from fractions import Fraction
from certificate_811_physical_second_primitive_top_lean import parse,mul,divide,emit_poly
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--column',type=int,default=0);c=ap.parse_args().column
 for name,pin in {'actual_physical_e0_second_terminal_coefficient12_common.json': '702c73ce7dcb35cd005d84ca645b697f82f2ed6e4a237b8d4864e0f6cb6045e4', 'actual_terminal_original_canonical_recovery_readback.json': '09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc', 'actual_physical_e0_second_primitive_canonical_top.json': '37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df', 'actual_physical_e0_second_primitive_source_schema.json': '92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d'}.items():
  assert hashlib.sha256((O/name).read_bytes()).hexdigest()==pin
 src=O/'actual_physical_e0_second_terminal_coefficient12.json';assert hashlib.sha256(src.read_bytes()).hexdigest()=='02c5cf2df8776d3ed61a4ef0f822aeb305761f04c2cafe6a94723a7857e78b0c';d=json.loads(src.read_text());row=d['comparisons12'][c]
 top=json.loads((O/'actual_physical_e0_second_primitive_canonical_top.json').read_text());full=json.loads((O/'actual_terminal_original_canonical_recovery_readback.json').read_text());schema=json.loads((O/'actual_physical_e0_second_primitive_source_schema.json').read_text());fm=dict(schema['original_F44_sparse32'])
 common=json.loads((O/'actual_physical_e0_second_terminal_coefficient12_common.json').read_text());cr=next(r for r in common['original_role_sums36']if r['column']==c and r['role']=='quotient');upper=json.loads((R/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json').read_text())
 def at(p):
  z={}
  for e,a in p.items():t=(e[0],e[1]+2*e[2],0,e[3]);z[t]=z.get(t,Fraction(0))+a
  return {e:a for e,a in z.items() if a}
 atoms=[{(e[0],e[1],0,e[2]):Fraction(int(a),int(b))for e,a,b in ts}for ts in upper['factors']]
 from certificate_811_physical_second_primitive_top_lean import factor
 ns=f'JonesRec.Skein.K811PhysicalTerminalQuotient{c:02d}'
 L=['import JonesRec.Skein.K811PhysicalOriginalFFlatActual','import JonesRec.Skein.K811PhysicalTerminalOriginalDomain',f'import JonesRec.Skein.K811PhysicalTerminalSparse{c:02d}','import JonesRec.Skein.K811PhysicalTerminalBalances',f'namespace {ns}','open K811PhysicalColorUpperSharedFractions','open K811PhysicalOriginalFFlatData','open Holonomic.TerminalOriginalTensor811.Data','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K','set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option linter.unusedSimpArgs false']
 defs={};polys={}
 def pp(name,p):polys[name]=p;defs[name]=emit_poly(L,name,p)
 def ev(name):return f'({name} v N (N^2) Z)'
 guarded=set()
 def guard(name):
  if name in guarded:return
  guarded.add(name);u,fs=factor(polys[name],atoms);prod='*'.join([f'({u} : K)']+[f'(Recon.PolynomialCircuit.eval ![v,N,Z] factor{i})^{m}'for i,m in fs]);simp=','.join(defs[name]+['Recon.PolynomialCircuit.eval','Matrix.cons_val_zero','Matrix.cons_val_one','Matrix.cons_val_two,Matrix.cons_val_three','Matrix.head_cons','Matrix.tail_cons']+[f'factor{i}'for i,m in fs]);pr=f'(by norm_num : ({u} : K) ≠ 0)'
  for i,m in fs:pr=f'(mul_ne_zero {pr} (pow_ne_zero {m} h.f{i}))'
  L.extend([f'theorem {name}_ne (v N Z : K) (h : UpperRegular v N Z) : {ev(name)} ≠ 0 := by',f'  have he : {ev(name)} = {prod} := by simp only [{simp}] <;> ring','  rw [he]',f'  exact {pr}'])
 terms=[];source_terms=[]
 selected=json.loads((O/'actual_physical_e0_pullback_char0_recipe.json').read_text());lift=lambda rows:[[e[:2]+[0,e[2]],a,b]for e,a,b in rows]
 for k,t in enumerate(cr['terms']):
  entry=row['original_sparse_products'][t['original_product_index']];f=entry['Cq_fraction_id'];shape=entry['B_shape_id'];rawF={k:lift(selected['literal_fraction_catalog'][f][k])for k in ['numerator','denominator']};rawS=schema['literal_four_shapes'][shape];e=entry['Et_original_fraction_id'];rawE=full['original_fraction_catalog4'][e]['original_fraction4'];prod=entry['reduced_generic_fraction'];ids=[]
  for label,raw in [('Fn',rawF['numerator']),('Fd',rawF['denominator']),('Sn',rawS['numerator']),('Sd',rawS['denominator']),('En',rawE['numerator']),('Ed',rawE['denominator']),('Pn',prod['numerator']),('Pd',prod['denominator'])]:pp(f'{label}{k}',at(parse(raw)))
  guard(f'Fd{k}');guard(f'Sd{k}');guard(f'Ed{k}');guard(f'Pd{k}')
  L +=[f'theorem q{k}_source (v N Z : K) : K811PhysicalInteriorModel.q{f} v N Z = {ev("Fn"+str(k))}/{ev("Fd"+str(k))} := by',f'  simp only [K811PhysicalInteriorModel.q{f},K811PhysicalOffset1Literals.fraction{f},K811PhysicalOffset1Literals.numerator{f},K811PhysicalOffset1Literals.denominator{f},Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]',f'  congr 1 <;> simp only [{",".join(defs["Fn"+str(k)]+defs["Fd"+str(k)])}] <;> ring']
  L +=[f'theorem s{k}_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) {shape} = {ev("Sn"+str(k))}/{ev("Sd"+str(k))} := by','  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]',f'  change '+['1','v^4*N^2','v^2','v^4'][shape]+'/'+['(1)','(v^4*N^2*N^2-1)','(v^2*N^2-1)','(v^4*(N^2)^2-2*v^2*N^2+1)'][shape]+f' = {ev("Sn"+str(k))}/{ev("Sd"+str(k))}',f'  congr 1 <;> simp only [{",".join(defs["Sn"+str(k)]+defs["Sd"+str(k)])}] <;> ring']
  for label,orig in [('En',f'originalNumerator{e}'),('Ed',f'originalDenominator{e}')]:L.extend([f'theorem {label}{k}_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] {orig} = {ev(label+str(k))} := by',f'  simp only [{orig},Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,{",".join(defs[label+str(k)])}] <;> ring'])
  # A local product cross has only the two original denominators.
  L.extend([f'theorem product{k} (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q{f} v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) {shape}) * originalValue{e} v N (N^2) Z = {ev("Pn"+str(k))}/{ev("Pd"+str(k))} := by',f'  rw [q{k}_source,s{k}_source,originalValue{e},En{k}_source,Ed{k}_source,div_mul_div_comm,div_mul_div_comm]',f'  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd{k}_ne v N Z h) (Sd{k}_ne v N Z h)) (Ed{k}_ne v N Z h)) (Pd{k}_ne v N Z h)).mpr',f'  simp only [{",".join(sum((defs[z+str(k)]for z in ["Fn","Fd","Sn","Sd","En","Ed","Pn","Pd"]),[]))}] <;> ring',f'#print axioms product{k}'])
  terms.append(t);source_terms.append(f'(K811PhysicalInteriorModel.q{f} v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) {shape}) * originalValue{e} v N (N^2) Z')
 pp('commonD',at(parse(common['integer_polynomial_catalog'][cr['common_denominator']])));guard('commonD')
 for k,t in enumerate(terms):
  pp(f'multiplier{k}',at(parse(common['integer_polynomial_catalog'][t['common_quotient']])));L.extend([f'theorem clearing{k} (v N Z : K) : {ev("Pd"+str(k))}*{ev("multiplier"+str(k))} = {ev("commonD")} := by',f'  simp only [{",".join(defs["Pd"+str(k)]+defs["multiplier"+str(k)]+defs["commonD"])}] <;> ring'])
 pp('targetN',at(parse(common['integer_polynomial_catalog'][cr['target_numerator']])));pp('targetD',at(parse(common['integer_polynomial_catalog'][cr['target_denominator']])));guard('targetD')
 L.extend([f'theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse{c:02d}.quotientSparse v N (N^2) Z = {ev("targetN")}/{ev("targetD")} := by',f'  unfold K811PhysicalTerminalSparse{c:02d}.quotientSparse','  rw ['+','.join(f'product{k} v N Z h'for k in range(len(terms)))+']'])
 for k in range(len(terms)):L.append(f'  have e{k} := Holonomic.FirstFluxCommonDenominator.fraction {ev("Pn"+str(k))} {ev("Pd"+str(k))} {ev("multiplier"+str(k))} {ev("commonD")} (Pd{k}_ne v N Z h) (commonD_ne v N Z h) (clearing{k} v N Z)')
 if polys['targetD']==polys['commonD']:
  L+=['  rw ['+','.join('e'+str(k)for k in range(len(terms)))+']','  simp only [← add_div]',f'  have he : {ev("targetD")} = {ev("commonD")} := by rfl','  rw [he]','  congr 1',f'  simp only [{",".join(defs["targetN"]+sum((defs["Pn"+str(k)]+defs["multiplier"+str(k)]for k in range(len(terms))),[]))}] <;> ring','#print axioms source_role']
 else:
  # Add the target clearing witness before the source_role theorem.
  split=next(i for i,x in enumerate(L) if x.startswith('theorem source_role'))
  prefix=L[:split];tail=L[split:];L=prefix
  pp('targetMultiplier',at(parse(common['integer_polynomial_catalog'][cr['target_quotient']])))
  L +=[f'theorem target_clearing (v N Z : K) : {ev("targetD")}*{ev("targetMultiplier")} = {ev("commonD")} := by',f'  simp only [{",".join(defs["targetD"]+defs["targetMultiplier"]+defs["commonD"])}] <;> ring']+tail
  L+=['  rw ['+','.join('e'+str(k)for k in range(len(terms)))+']','  simp only [← add_div]',f'  have et := Holonomic.FirstFluxCommonDenominator.fraction {ev("targetN")} {ev("targetD")} {ev("targetMultiplier")} {ev("commonD")} (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)','  rw [et]','  congr 1',f'  simp only [{",".join(defs["targetN"]+defs["targetMultiplier"]+sum((defs["Pn"+str(k)]+defs["multiplier"+str(k)]for k in range(len(terms))),[]))}] <;> ring','#print axioms source_role']
 role=next(t for t in row['signed_contracted_roles4'] if t['role']=='quotient');si,sd=role['signed_numerator'],role['denominator'];L +=[f'theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse{c:02d}.quotientSparse v N (N^2) Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p{si} / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p{sd} := by','  rw [source_role v N Z h]',f'  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne{sd} v N Z h)).mpr',f'  simp only [{",".join(defs["targetN"]+defs["targetD"])},K811PhysicalTerminalBalances.p{si},K811PhysicalTerminalBalances.p{sd},Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring','#print axioms signed_source_role','end',f'end {ns}']
 p=R/f'lean/JonesRec/Skein/K811PhysicalTerminalQuotient{c:02d}.lean';p.write_text('\n'.join(L)+'\n');print(json.dumps(dict(source=str(p),products=len(terms),kernel_checked=False)))
if __name__=='__main__':main()
