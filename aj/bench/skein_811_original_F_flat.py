"""Bind all14 original nested primitives to immutable flat rational fractions.
Reuse the existing eleven original denominator guards and actual allNat proof.
The exporter never assumes a source vanishes and never changes F4/F12.
"""
import pathlib,json,hashlib,re,argparse
from fractions import Fraction
from certificate_811_physical_second_primitive_top_lean import parse,mul,divide,factor,emit_poly,balanced,expr
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811';NS='JonesRec.Skein.K811PhysicalOriginalFFlatData'
def main():
 p=O/'actual_physical_e0_second_primitive_canonical_top.json';assert hashlib.sha256(p.read_bytes()).hexdigest()=='37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df';d=json.loads(p.read_text());src=R/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveData811.lean';raw=src.read_text();assert hashlib.sha256(src.read_bytes()).hexdigest()=='bcdb50ccf33528d1b7850fd0d6a5bca8147ec4157f8f1fe9193facfeafac1686'
 cat=[];ci={};parts={};atoms=[]
 for r in d['original_nested_F14']:
  nums=[]
  for kind in ['numerator','denominator']:
   for t in r['original_nested_expression'][kind]:
    key=json.dumps(t['coefficient'],sort_keys=True,separators=(',',':'))
    if key not in ci:ci[key]=len(cat);cat.append(t['coefficient'])
    if kind=='numerator':nums.append((ci[key],t['integrated_index_power']))
    else:assert ci[key]==2;outer=t['integrated_index_power']
  parts[r['id']]=(nums,outer)
  for f in r['quotient_denominator_factor_recipe']['factors']:
   a=parse(f['polynomial'])
   if a not in atoms:atoms.append(a)
 assert len(cat)==34 and len(atoms)==11 and atoms[0]=={(0,0,1,0):Fraction(1)}
 lift=lambda rows:[[e[:2]+[0,e[2]],a,b] for e,a,b in rows]
 den={i:parse(lift(x['denominator'])) for i,x in enumerate(cat)}
 lines=['import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards','import JonesRec.Holonomic.FirstFluxCommonDenominator',f'namespace {NS}','open Holonomic.PhysicalSecondPrimitiveData811','open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K','set_option maxHeartbeats 0','set_option maxRecDepth 100000'];defs={};meta={};mdefs={}
 for c,D in den.items():
  u,fs=factor(D,atoms);meta[c]=(u,fs);prod='*'.join([f'({u} : K)']+[f'(atom v N Y Z {a})^{m}'for a,m in fs]);lines.append(f'def denominatorProduct{c} (v N Y Z : K) : K := {prod}')
 for k,(terms,outer) in parts.items():
  cs=[c for c,_ in terms];common=max(cs,key=lambda c:max(sum(e) for e in den[c]));assert all(divide(den[common],den[c]) is not None for c in cs)
  lines +=[f'def commonDenominator{k} (v N Y Z : K) : K := coefficientDenominator{common} v N Y Z']
  for j,c in enumerate(cs):mdefs[k,j]=emit_poly(lines,f'multiplier{k}_{j}',divide(den[common],den[c]))
  lines.append(f'def jointNumerator{k} (v N Y Z : K) : K := '+balanced([f'coefficientNumerator{c} v N Y Z*multiplier{k}_{j} v N Y Z*Y^{power}' for j,(c,power) in enumerate(terms)]))
  r=d['original_nested_F14'][k];defs[k,'numerator']=emit_poly(lines,f'flatNumerator{k}',parse(r['original_flat_fraction']['numerator']));defs[k,'denominator']=emit_poly(lines,f'flatDenominator{k}',parse(r['original_flat_fraction']['denominator']));lines.append(f'def flatValue{k} (v N Y Z : K) : K := flatNumerator{k} v N Y Z/flatDenominator{k} v N Y Z');u,fs=factor(parse(r['original_flat_fraction']['denominator']),atoms);meta[k,'flat']=(u,fs)
 lines +=['end',f'end {NS}'];p=R/'lean/JonesRec/Skein/K811PhysicalOriginalFFlatData.lean';p.write_text('\n'.join(lines)+'\n')
 def names(pref,c):return [f'{pref}{c}']+re.findall(r'^def ('+pref+str(c)+r'part\d+) ',raw,re.M)
 top='Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data';atomnames=[top+'.atom']+[top+f'.atom{i}' for i in range(11)]+[top+f'.atom{i}part0' for i in range(11)]
 def neproof(u,fs):
  z=f'(by norm_num : ({u} : K) ≠ 0)'
  for a,m in fs:z=f'mul_ne_zero ({z}) (pow_ne_zero {m} (h.nonzero {a}))'
  return z
 for k,(terms,outer) in parts.items():
  common=max([c for c,_ in terms],key=lambda c:max(sum(e) for e in den[c]));ns=f'JonesRec.Skein.K811PhysicalOriginalFFlat{k:02d}';ll=['import JonesRec.Skein.K811PhysicalOriginalFFlatData',f'namespace {ns}','open Holonomic.PhysicalSecondPrimitiveData811','open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)','open K811PhysicalOriginalFFlatData','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
  for c in sorted(set([c for c,_ in terms])):
   ll +=[f'theorem denominator_ne{c} (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator{c} v N Y Z ≠ 0 := by',f'  have he : coefficientDenominator{c} v N Y Z = denominatorProduct{c} v N Y Z := by',f'    change coefficientDenominator{c} v N Y Z = '+('*'.join([f'({meta[c][0]} : K)']+[f'({expr(atoms[a])})^{m}' for a,m in meta[c][1]])),f'    simp only [{",".join(names("coefficientDenominator",c))}] <;> ring','  rw [he]',f'  unfold denominatorProduct{c}',f'  exact {neproof(*meta[c])}']
  for j,(c,pow_) in enumerate(terms):ll +=[f'theorem common_product{j} (v N Y Z : K) : coefficientDenominator{c} v N Y Z*multiplier{k}_{j} v N Y Z = commonDenominator{k} v N Y Z := by',f'  simp only [{",".join(dict.fromkeys(names("coefficientDenominator",c)+names("coefficientDenominator",common)+mdefs[k,j]+[f"commonDenominator{k}"]))}] <;> ring']
  ll +=[f'theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive{k} v N Y Z = jointNumerator{k} v N Y Z/(commonDenominator{k} v N Y Z*Y^{outer}) := by',f'  have hc : commonDenominator{k} v N Y Z ≠ 0 := denominator_ne{common} v N Y Z h']
  for j,(c,power) in enumerate(terms):ll +=[f'  have e{j} := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator{c} v N Y Z) (coefficientDenominator{c} v N Y Z) (multiplier{k}_{j} v N Y Z) (commonDenominator{k} v N Y Z) (denominator_ne{c} v N Y Z h) hc (common_product{j} v N Y Z)']
  ll +=[f'  simp only [originalPrimitive{k},primitiveNumerator{k},primitiveDenominator{k},originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]','  simp only ['+','.join(f'originalCoefficient{c}'for c,_ in terms)+']','  rw ['+','.join(f'e{j}'for j in range(len(terms)))+']',f'  simp only [jointNumerator{k},div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]']
  u,fs=meta[k,'flat'];prod='*'.join([f'({u} : K)']+[f'(atom v N Y Z {a})^{m}'for a,m in fs]);ll +=[f'theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator{k} v N Y Z ≠ 0 := by',f'  have he : flatDenominator{k} v N Y Z = {prod} := by',f'    change flatDenominator{k} v N Y Z = '+('*'.join([f'({u} : K)']+[f'({expr(atoms[a])})^{m}' for a,m in fs])),f'    simp only [{",".join(defs[k,"denominator"])}] <;> ring','  rw [he]',f'  exact {neproof(u,fs)}']
  alln=list(dict.fromkeys(defs[k,'numerator']+defs[k,'denominator']+[f'jointNumerator{k}',f'commonDenominator{k}']+names('coefficientDenominator',common)+[x for c,_ in terms for x in names('coefficientNumerator',c)]+[x for j in range(len(terms)) for x in mdefs[k,j]]));ll +=[f'theorem flat_cross (v N Y Z : K) : jointNumerator{k} v N Y Z*flatDenominator{k} v N Y Z = flatNumerator{k} v N Y Z*(commonDenominator{k} v N Y Z*Y^{outer}) := by',f'  simp only [{",".join(alln)}] <;> ring',f'theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive{k} v N Y Z = flatValue{k} v N Y Z := by',f'  rw [nested_common v N Y Z h,flatValue{k}]',f'  exact (div_eq_div_iff (mul_ne_zero (denominator_ne{common} v N Y Z h) (pow_ne_zero {outer} (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)','#print axioms source_flat','end',f'end {ns}'];p=R/f'lean/JonesRec/Skein/K811PhysicalOriginalFFlat{k:02d}.lean';p.write_text('\n'.join(ll)+'\n')
 print(json.dumps(dict(data='K811PhysicalOriginalFFlatData',primitives=len(parts),actual_regular_reused=True,source_flat_kernel_checked=False)))
if __name__=='__main__':main()
