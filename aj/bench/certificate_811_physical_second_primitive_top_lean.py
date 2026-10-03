#!/usr/bin/env python3
"""Render bounded original nested F-to-future-quotient comparisons.

The six surviving original F expressions are imported, never replaced.
Polynomial common denominators are assembled before any field cancellation.
"""
import argparse,hashlib,json,re
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
ART=ROOT/'out/holonomic_source/parallel_811/actual_physical_e0_second_primitive_canonical_top.json'
PIN='37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df'
ORIGINAL=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveData811.lean'
DATA_PIN='bcdb50ccf33528d1b7850fd0d6a5bca8147ec4157f8f1fe9193facfeafac1686'
DIR=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveTopQuotients811'
NS='JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811'
IDS=[3,5,9,10,11,13]

def parse(raw):return {tuple(e):Fraction(int(a),int(b)) for e,a,b in raw if int(a)}
def mul(a,b):
 c={}
 for e,x in a.items():
  for f,y in b.items():
   k=tuple(i+j for i,j in zip(e,f));c[k]=c.get(k,0)+x*y
 return {k:v for k,v in c.items() if v}
def divide(a,b):
 a=dict(a);q={};eb=max(b);cb=b[eb]
 while a:
  ea=max(a);e=tuple(x-y for x,y in zip(ea,eb))
  if min(e)<0:return None
  x=a[ea]/cb;q[e]=q.get(e,0)+x
  for k,y in mul({e:x},b).items():
   a[k]=a.get(k,0)-y
   if not a[k]:a.pop(k)
 return q

def balanced(xs):
 if not xs:return '(0 : K)'
 if len(xs)==1:return xs[0]
 n=len(xs)//2;return '('+balanced(xs[:n])+'+'+balanced(xs[n:])+')'
def expr(p):
 xs=[]
 for e,c in sorted(p.items()):
  assert c.denominator==1
  fs=[] if c==1 else [f'({c.numerator} : K)']
  for a,n in zip(['v','N','Y','Z'],e):
   if n:fs.append(a if n==1 else f'{a}^({n} : ℕ)')
  xs.append('('+'*'.join(fs or ['(1 : K)'])+')')
 return balanced(xs)
def emit_poly(lines,name,p):
 items=list(sorted(p.items()));parts=[]
 for i in range(0,len(items),16):
  part=name+'part'+str(i//16);parts.append(part+' v N Y Z')
  lines.append(f'def {part} (v N Y Z : K) : K := {expr(dict(items[i:i+16]))}')
 lines.append(f'def {name} (v N Y Z : K) : K := {balanced(parts)}')
 return [name]+[name+'part'+str(i//16) for i in range(0,len(items),16)]
def header(imports,ns):return [*[f'import {i}' for i in imports],'',f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]','set_option maxHeartbeats 3000000','set_option maxRecDepth 10000','set_option linter.unusedVariables false','set_option linter.unusedSimpArgs false']
def factor(p,atoms):
 p=dict(p);fs=[]
 for i,a in enumerate(atoms):
  k=0
  while True:
   q=divide(p,a)
   if q is None:break
   p=q;k+=1
  if k:fs.append((i,k))
 if len(p)!=1 or next(iter(p))!=(0,0,0,0):raise ValueError('unfactored original denominator')
 c=next(iter(p.values()));assert c.denominator==1
 return int(c),fs

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
 assert hashlib.sha256(ART.read_bytes()).hexdigest()==PIN
 assert hashlib.sha256(ORIGINAL.read_bytes()).hexdigest()==DATA_PIN
 d=json.loads(ART.read_bytes());rawtext=ORIGINAL.read_text();cat=[];ci={};parts={}
 for r in d['original_nested_F14']:
  current=[]
  for term in r['original_nested_expression']['numerator']:
   coeff=term['coefficient'];key=json.dumps(coeff,sort_keys=True,separators=(',',':'))
   if key not in ci:ci[key]=len(cat);cat.append(coeff)
   current.append((ci[key],term['integrated_index_power']))
  # Preserve constant originalCoefficient2, which enters every outer denominator.
  for term in r['original_nested_expression']['denominator']:
   coeff=term['coefficient'];key=json.dumps(coeff,sort_keys=True,separators=(',',':'))
   if key not in ci:ci[key]=len(cat);cat.append(coeff)
  parts[r['id']]=current
 assert len(cat)==34
 atoms=[]
 for r in d['original_nested_F14']:
  for f in r['quotient_denominator_factor_recipe']['factors']:
   p=parse(f['polynomial'])
   if p not in atoms:atoms.append(p)
 assert len(atoms)==11
 lines=header(['JonesRec.Holonomic.PhysicalSecondPrimitiveData811','JonesRec.Holonomic.ThirdSourceGuard811'],NS+'.Data')
 lines+=['open PhysicalSecondPrimitiveData811',f'/-! Original signed source {PIN}; six actual surviving top primitive IDs. -/']
 atom_defs=[]
 for i,p in enumerate(atoms):atom_defs+=emit_poly(lines,f'atom{i}',p)
 lines+=['def atom (v N Y Z : K) : Fin 11 → K := !['+','.join(f'atom{i} v N Y Z' for i in range(11))+']','structure Regular (v N Y Z : K) : Prop where','  nonzero : ∀ i : Fin 11, atom v N Y Z i ≠ 0']
 metadata={};defs={}
 relevant=sorted({c for k in IDS for c,_ in parts[k]})
 for c in relevant:
  p=parse([[e[:2]+[0,e[2]],a,b] for e,a,b in cat[c]['denominator']]);unit,fs=factor(p,atoms)
  lines.append(f'def coefficientDenominatorProduct{c} (v N Y Z : K) : K := '+'*'.join([f'({unit} : K)']+[f'(atom v N Y Z {i})^{m}'for i,m in fs]))
  metadata[c]=(unit,fs)
 for k in IDS:
  r=d['original_nested_F14'][k]
  for pref,key in [('quotient','regularized_quotient_fraction'),('future','future_quotient_fraction')]:
   defs[k,pref,'numerator']=emit_poly(lines,f'{pref}Numerator{k}',parse(r[key]['numerator']))
   defs[k,pref,'denominator']=emit_poly(lines,f'{pref}Denominator{k}',parse(r[key]['denominator']))
   lines.append(f'def {pref}Value{k} (v N Y Z : K) : K := {pref}Numerator{k} v N Y Z/{pref}Denominator{k} v N Y Z')
  dens=[parse([[e[:2]+[0,e[2]],a,b]for e,a,b in cat[c]['denominator']])for c,_ in parts[k]]
  common=max(zip(parts[k],dens),key=lambda cp:sum(max(cp[1])))
  cD=common[0][0];dp=common[1];ms=[divide(dp,p)for p in dens];assert all(m is not None for m in ms)
  lines.append(f'def commonDenominator{k} (v N Y Z : K) : K := coefficientDenominator{cD} v N Y Z')
  for j,m in enumerate(ms):lines.append(f'def multiplier{k}_{j} (v N Y Z : K) : K := {expr(m)}')
  joint=balanced([f'coefficientNumerator{c} v N Y Z*multiplier{k}_{j} v N Y Z*Y^{p}' for j,(c,p)in enumerate(parts[k])])
  lines.append(f'def jointNumerator{k} (v N Y Z : K) : K := {joint}')
  qdm=divide(parse(r['regularized_quotient_fraction']['denominator']),dp)
  assert qdm is not None and len(qdm)==1 and next(iter(qdm))==(0,0,1,0)
  sign=next(iter(qdm.values()));assert sign in [1,-1]
  metadata[k,'common']=cD;metadata[k,'sign']=int(sign)
 lines+=['end',f'end {NS}.Data']
 outputs={'Data.lean':'\n'.join(lines)+'\n'}
 gl=header([f'JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data'],NS+'.Guards')
 gl+=['open Data','theorem actual_regular (v : K) [Algebra ℚ K] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) :','    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by','  have hp := ThirdSourceGuard811.projection_regular_at v hv n k3','  have hm := ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k3','  have hY : (v^k2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.v_ne)','  refine ⟨?_⟩','  intro i; fin_cases i']
 for i,p in enumerate(atoms):
  s=expr(p)
  if p=={(0,0,1,0):Fraction(1)}:proof='hY'
  elif p=={(0,1,0,0):Fraction(1)}:proof='hp.N_ne'
  elif p=={(1,0,0,0):Fraction(1)}:proof='hp.v_ne'
  elif p=={(0,0,0,0):Fraction(-1),(2,1,0,0):Fraction(1)}:proof='hp.color2Minus'
  elif p=={(0,0,0,0):Fraction(1),(2,1,0,0):Fraction(1)}:proof='hp.color2Plus'
  elif p=={(0,0,0,0):Fraction(-1),(1,1,0,0):Fraction(1)}:proof='hp.colorMinus'
  elif p=={(0,0,0,0):Fraction(1),(1,1,0,0):Fraction(1)}:proof='hp.colorPlus'
  elif p=={(0,0,0,0):Fraction(-1),(3,2,0,0):Fraction(1)}:proof='hp.oddMinus'
  elif p=={(0,0,0,0):Fraction(1),(3,2,0,0):Fraction(1)}:proof='hp.oddPlus'
  elif p=={(0,0,0,0):Fraction(-1),(0,0,0,1):Fraction(2)}:proof='hp.frame'
  elif p=={(0,0,0,0):Fraction(-1),(4,2,0,1):Fraction(1)}:proof='hm'
  else:raise ValueError(s)
  gl.append(f'  · simpa [atom,atom{i},atom{i}part0,sub_eq_add_neg,add_comm,pow_mul,Nat.mul_comm] using {proof}')
 gl+=['#print axioms actual_regular','end',f'end {NS}.Guards'];outputs['Guards.lean']='\n'.join(gl)+'\n'
 for k in IDS:
  ll=header([f'JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards','JonesRec.Holonomic.FirstFluxCommonDenominator'],NS+f'.F{k}')
  ll+=['open Data PhysicalSecondPrimitiveData811']
  for c,_ in parts[k]:
   names=[f'coefficientDenominator{c}']+re.findall(r'^def (coefficientDenominator'+str(c)+r'part\d+) ',rawtext,re.M)
   ll += [f'theorem denominator_binding{c} (v N Y Z : K) :',f'    coefficientDenominator{c} v N Y Z=coefficientDenominatorProduct{c} v N Y Z := by',f'  simp [{",".join(names)},coefficientDenominatorProduct{c},atom,{",".join(atom_defs)},Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring']
   unit,fs=metadata[c];proof=f'(by norm_num : ({unit} : K) ≠ 0)'
   for a,m in fs:proof=f'mul_ne_zero ({proof}) (pow_ne_zero {m} (h.nonzero {a}))'
   ll +=[f'theorem denominator_ne{c} (v N Y Z : K) (h : Regular v N Y Z) :',f'    coefficientDenominator{c} v N Y Z ≠ 0 := by',f'  rw [denominator_binding{c}]',f'  unfold coefficientDenominatorProduct{c}',f'  exact {proof}']
  cD=metadata[k,'common'];sign=metadata[k,'sign']
  ll += [f'theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator{k} v N Y Z≠0 :=',f'  denominator_ne{cD} v N Y Z h']
  for j,(c,p)in enumerate(parts[k]):
   names=[f'coefficientDenominator{c}',f'coefficientDenominator{cD}']+re.findall(r'^def (coefficientDenominator(?:'+str(c)+'|'+str(cD)+r')part\d+) ',rawtext,re.M)
   ll +=[f'theorem common_product{j} (v N Y Z : K) :',f'    coefficientDenominator{c} v N Y Z*multiplier{k}_{j} v N Y Z=commonDenominator{k} v N Y Z := by',f'  simp only [{",".join(dict.fromkeys(names))},multiplier{k}_{j},commonDenominator{k}] <;> ring']
  dn=defs[k,'quotient','denominator']
  names=[f'coefficientDenominator{cD}']+re.findall(r'^def (coefficientDenominator'+str(cD)+r'part\d+) ',rawtext,re.M)
  ll +=[f'theorem quotient_denominator_binding (v N Y Z : K) :',f'    quotientDenominator{k} v N Y Z=({sign} : K)*commonDenominator{k} v N Y Z*Y := by',f'  simp only [{",".join(dn+names)},commonDenominator{k}] <;> ring',f'theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator{k} v N Y Z≠0 := by','  rw [quotient_denominator_binding]',f'  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)']
  # atom 0 is Y in original factor order; assert this before writing.
  assert atoms[0]=={(0,0,1,0):Fraction(1)}
  nn=defs[k,'quotient','numerator']
  for c,_ in parts[k]:nn +=[f'coefficientNumerator{c}']+re.findall(r'^def (coefficientNumerator'+str(c)+r'part\d+) ',rawtext,re.M)
  ll +=[f'theorem numerator_binding (v N Y Z : K) :',f'    jointNumerator{k} v N Y Z=(Y-v^2*N^2)*({sign} : K)*quotientNumerator{k} v N Y Z := by',f'  simp only [jointNumerator{k},{",".join(dict.fromkeys(nn))},{",".join(f"multiplier{k}_{j}"for j in range(3))}] <;> ring']
  ll +=[f'theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :',f'    originalPrimitive{k} v N Y Z=jointNumerator{k} v N Y Z/(commonDenominator{k} v N Y Z*Y) := by']
  for j,(c,p)in enumerate(parts[k]):ll +=[f'  have e{j} := FirstFluxCommonDenominator.fraction (coefficientNumerator{c} v N Y Z) (coefficientDenominator{c} v N Y Z) (multiplier{k}_{j} v N Y Z) (commonDenominator{k} v N Y Z) (denominator_ne{c} v N Y Z h) (common_ne v N Y Z h) (common_product{j} v N Y Z)']
  ll +=[f'  simp only [originalPrimitive{k},primitiveNumerator{k},primitiveDenominator{k},originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]']
  ll +=['  simp only ['+','.join(f'originalCoefficient{c}'for c,_ in parts[k])+']',f'  rw [{",".join(f"e{j}"for j in range(3))}]',f'  simp only [jointNumerator{k},div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]']
  ll +=[f'theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :',f'    originalPrimitive{k} v N Y Z=(Y-v^2*N^2)*quotientValue{k} v N Y Z := by',f'  rw [nested_common v N Y Z h,numerator_binding,quotientValue{k},quotient_denominator_binding]',f'  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring']
  # original polynomial future cross without rational expansions.
  futuredefs=defs[k,'future','numerator']+defs[k,'future','denominator']+defs[k,'quotient','numerator']+defs[k,'quotient','denominator']
  ll +=[f'theorem future_cross (v N Z : K) :',f'    quotientNumerator{k} v N (v^2*N^2) Z*futureDenominator{k} v N 1 Z=futureNumerator{k} v N 1 Z*quotientDenominator{k} v N (v^2*N^2) Z := by',f'  simp only [{",".join(futuredefs)}] <;> ring']
  unit,fs=factor(parse(d['original_nested_F14'][k]['future_quotient_fraction']['denominator']),atoms)
  prod='*'.join([f'({unit} : K)']+[f'(atom v N 1 Z {a})^{m}'for a,m in fs])
  # future field Regular at v^2N² entails every atom except Y; new Y=1 always regular.
  ll +=[f'theorem future_denominator_binding (v N Z : K) : futureDenominator{k} v N 1 Z={prod} := by',f'  simp [{",".join(defs[k,"future","denominator"])},atom,{",".join(atom_defs)},Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring']
  pr=f'(by norm_num : ({unit} : K) ≠ 0)'
  for a,m in fs:
   assert a!=0
   pr=f'mul_ne_zero ({pr}) (pow_ne_zero {m} (by simpa [atom,{",".join(atom_defs)},Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero {a}))'
  ll +=[f'theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator{k} v N 1 Z≠0 := by',f'  rw [future_denominator_binding]',f'  exact {pr}',f'theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :',f'    quotientValue{k} v N (v^2*N^2) Z=futureValue{k} v N 1 Z := by',f'  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)']
  ll +=['#print axioms quotient_binding','#print axioms future_binding','end',f'end {NS}.F{k}'];outputs[f'F{k}.lean']='\n'.join(ll)+'\n'
 DIR.mkdir(parents=True,exist_ok=True)
 for name,text in outputs.items():
  p=DIR/name
  if args.check:assert p.read_text()==text,'regeneration changed '+name
  else:p.write_text(text)
 print(json.dumps({'files':len(outputs),'surviving_original_F_ids':IDS,'source_sha256':PIN,'original_data_sha256':DATA_PIN,'exact_byte_regeneration':args.check,'kernel_comparisons_complete':False}))
if __name__=='__main__':main()
