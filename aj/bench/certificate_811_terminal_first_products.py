#!/usr/bin/env python3
"""Opaque factor products and bounded original-to-reduced fraction links."""
import hashlib,json
from fractions import Fraction
from pathlib import Path
from certificate_811_terminal_first_difference_binding import ROOT,SOURCE,PIN,NEW,NEW_PIN,NS as R
from certificate_811_terminal_first_binding import circuit,polynomial
from certificate_lean_original_readback import mul
from certificate_811_terminal_first_shift import header,write
NS='JonesRec.Holonomic.TerminalFirstDifferenceProducts811'
DIRECTORY=ROOT/'lean/JonesRec/Holonomic/TerminalFirstDifferenceProducts811'

def main():
 assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==PIN
 assert hashlib.sha256(NEW.read_bytes()).hexdigest()==NEW_PIN
 old=json.loads(SOURCE.read_text());new=json.loads(NEW.read_text());oc=old['literal_fraction_catalog'];nc=new['literal_reduced_fraction_catalog']
 atoms={}
 for e in oc:
  for f in e['exact_denominator_factor_recipe']['factors']:
   key=json.dumps(f['polynomial']);atoms.setdefault(key,len(atoms))
 links=[];oldids=set()
 for row in new['rows']:
  for d in row['differences4']:
   for term in d['original_summands']:
    if 'physical_flux_original_fraction_id' in term:
     b=term['physical_flux_original_fraction_id'];links.append(('neg',b,None,term['reduced_product_fraction_id']));oldids.add(b)
    else:
     a,b=term['divided_flux_original_fraction_id'],term['unweighted_pair_original_fraction_id'];links.append(('oldprod',a,b,term['reduced_product_fraction_id']));oldids.update([a,b])
  for e in row['effective_embedding2']:
   for term in e['summands']:
    a,b=term['difference_fraction_id'],term['embedding_original_fraction_id'];links.append(('newprod',a,b,term['reduced_product_fraction_id']));oldids.add(b)
   if e['original_target_fraction_id'] is not None:
    links.append(('target',e['original_target_fraction_id'],None,e['target_fraction_id']));oldids.add(e['original_target_fraction_id'])
 links=list(dict.fromkeys(links))
 cores={}
 def factor_expression(terms):
  key=json.dumps(terms)
  if key in atoms:return f'factorValue v N X {atoms[key]}'
  fid=cores.setdefault(key,len(cores));return f'core{fid} v N X'
 def expression(recipe):
  unit=Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator']));assert unit.denominator==1
  s=f'({unit.numerator} : K)'
  for f in recipe['factors']:s+=f'*({factor_expression(f["polynomial"])})^{f["multiplicity"]}'
  return s
 oldproducts={i:expression(oc[i]['exact_numerator_factor_recipe']) for i in sorted(oldids)}
 newproducts={i:expression(e['exact_signed_numerator_factor_recipe']) for i,e in enumerate(nc)}
 lines=header(['JonesRec.Holonomic.TerminalFirstDifferenceRecipes811'],NS+'.FactorData')
 for key,fid in cores.items():lines += [f'def core{fid} (v N X : K) : K := eval ![v,N,X] {circuit(json.loads(key))}']
 for i,s in oldproducts.items():lines += [f'def oldNumeratorProduct{i} (v N X : K) : K := {s}']
 for i,s in newproducts.items():lines += [f'def newNumeratorProduct{i} (v N X : K) : K := {s}']
 lines+=['end',f'end {NS}.FactorData'];DIRECTORY.mkdir(parents=True,exist_ok=True);write(DIRECTORY/'FactorData.lean',lines)
 bindings=[]
 for label,ids,catalog in [('O',sorted(oldids),oc),('N',range(31),nc)]:
  for i in ids:
   e=catalog[i];recipe=e['exact_numerator_factor_recipe' if label=='O' else 'exact_signed_numerator_factor_recipe'];prefix='' if label=='O' else R+'.'
   exprname=('old' if label=='O' else 'new')+f'NumeratorProduct{i}'
   namespace=NS+f'.{label}{i}'
   lines=header([NS+'.FactorData'],namespace)+['open FactorData']
   numerator='originalNumerator'+str(i) if label=='O' else prefix+'numerator'+str(i)
   needed=[cores[json.dumps(f['polynomial'])] for f in recipe['factors'] if json.dumps(f['polynomial']) in cores]
   defs=[numerator,exprname,'TerminalFirstGuards811.factor_binding','eval']+['core'+str(j) for j in needed]
   lines += [f'theorem numerator_binding (v N X : K) :',f'    eval ![v,N,X] {numerator}={exprname} v N X := by','  simp ['+','.join(defs)+'] <;> ring']
   if label=='N':
    lines += [f'theorem denominator_binding (v N X : K) :',f'    eval ![v,N,X] {prefix}denominator{i}={prefix}denominatorProduct{i} v N X := by',f'  simp [{prefix}denominator{i},{prefix}denominatorProduct{i},TerminalFirstGuards811.factor_binding,eval] <;> ring']
    r=e['exact_signed_denominator_factor_recipe'];unit=r['unit_numerator'];assert unit in ['1','-1'] and r['unit_denominator']=='1'
    proof=f'(by norm_num : ({unit} : K) ≠ 0)'
    for f in r['factors']:
     aid=atoms[json.dumps(f['polynomial'])];assert aid!=14
     proof=f'mul_ne_zero ({proof}) (pow_ne_zero {f["multiplicity"]} (h.nonzero {aid} (by decide)))'
    lines += [f'theorem denominator_regular (v N X : K) (h : Regular v N X) :',f'    {prefix}denominatorProduct{i} v N X ≠ 0 := by',f'  unfold {prefix}denominatorProduct{i}',f'  exact {proof}', '#print axioms denominator_binding','#print axioms denominator_regular']
   lines+=['#print axioms numerator_binding','end',f'end {namespace}'];write(DIRECTORY/f'{label}{i}.lean',lines);bindings.append(NS+f'.{label}{i}')
 shiftids={0,1,2,3,8,9,10,11,24,25,28,29,45};basicids=set(range(46,55))|{65}
 # Additional old target denominator bindings12,13,30 already frozen.
 def oldden(i):
  if i in shiftids:return 'TerminalFirstShiftBinding811.Denominators.binding'+str(i)
  if i in basicids:return 'TerminalFirstBindings811.denominator_binding'+str(i)
  if i in [12,13,30]:return 'TerminalFirstDeltaBinding811.Denominators.binding'+str(i)
  assert i==64;return None
 productmodules=[]
 for k,(kind,a,b,t) in enumerate(links):
  name=f'P{k}';namespace=NS+'.'+name
  orig=[a] if kind in ['neg','target'] else [a,b] if kind=='oldprod' else [b]
  newids=[t]+([a] if kind=='newprod' else [])
  imports=[NS+'.O'+str(i) for i in dict.fromkeys(orig)]+[NS+'.N'+str(i) for i in dict.fromkeys(newids)]+['JonesRec.Holonomic.TerminalFirstShiftBinding811.Denominators','JonesRec.Holonomic.TerminalFirstBindings811','JonesRec.Holonomic.TerminalFirstDeltaBinding811.Denominators']
  lines=header(imports,namespace)+['open FactorData']
  av=f'originalValue v N X {a}' if kind!='newprod' else f'{R}.value{a} v N X'
  bv=f'originalValue v N X {b}' if b is not None else None
  lhs=f'-({av})' if kind=='neg' else av if kind=='target' else f'(-({av}))*({bv})' if kind=='oldprod' else f'({av})*({bv})'
  lines += ['theorem product_binding (v N X : K) (h : Regular v N X) :',f'    {lhs}={R}.value{t} v N X := by']
  for i in range(20):
   if i!=14:lines += [f'  have f{i} : factorValue v N X {i} ≠ 0 := h.nonzero {i} (by decide)']
  # Each rational leaf rewrites only individual literal polynomial pairs.
  defs=[R+'.value'+str(i) for i in dict.fromkeys(newids)]+['originalValue','originalNumerator','originalDenominator']
  # change avoids unfolding the full original71 selectors.
  oldraw=lambda i:f'(eval ![v,N,X] originalNumerator{i}/eval ![v,N,X] originalDenominator{i})'
  newraw=lambda i:f'(eval ![v,N,X] {R}.numerator{i}/eval ![v,N,X] {R}.denominator{i})'
  ar=oldraw(a) if kind!='newprod' else newraw(a);br=oldraw(b) if b is not None else ''
  rawlhs='-('+ar+')' if kind=='neg' else ar if kind=='target' else '(-('+ar+'))*'+br if kind=='oldprod' else ar+'*'+br
  lines += ['  change '+rawlhs+'='+newraw(t)]
  rw=[];simpterms=[]
  for i in dict.fromkeys(orig):
   rw.append('O'+str(i)+'.numerator_binding');simpterms.append('oldNumeratorProduct'+str(i))
   den=oldden(i)
   if den:rw.append(den);simpterms.append('denominatorProduct'+str(i))
   else:simpterms+=['originalDenominator64','eval']
  for i in dict.fromkeys(newids):rw += ['N'+str(i)+'.numerator_binding','N'+str(i)+'.denominator_binding'];simpterms += ['newNumeratorProduct'+str(i),R+'.denominatorProduct'+str(i)]
  lines += ['  rw ['+','.join(rw)+']','  simp only ['+','.join(simpterms)+']','  all_goals field_simp (discharger := first','    | field_simp_discharge']+[f'    | exact f{i}' for i in range(20) if i!=14]+['  )','  all_goals ring','#print axioms product_binding','end',f'end {namespace}']
  write(DIRECTORY/(name+'.lean'),lines);productmodules.append(NS+'.'+name)
 manifest={'source':NEW_PIN,'original71':PIN,'cores':len(cores),'oldids':sorted(oldids),'links':[{'module':m,'kind':x[0],'a':x[1],'b':x[2],'target':x[3]} for m,x in zip(productmodules,links)],'binding_modules':bindings,'product_modules':productmodules,'ann_all_proved':False}
 Path('/tmp/terminal_first_difference_products_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'cores':len(cores),'bindings':len(bindings),'products':len(links),'ann_all_proved':False}))
if __name__=='__main__':main()
