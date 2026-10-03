#!/usr/bin/env python3
"""Explicit common-denominator polynomial assembly; no nested rational search."""
import hashlib,json,re
from fractions import Fraction
from pathlib import Path
from certificate_811_terminal_first_difference_binding import ROOT,SOURCE,PIN,NEW,NEW_PIN,NS as R
from certificate_811_terminal_first_binding import circuit,polynomial
from certificate_lean_original_readback import mul
from certificate_811_terminal_first_shift import header,write
COMMON=ROOT/'out/holonomic_source/parallel_811/actual_integrated_terminal_first_difference4_common_char0.json'
COMMON_PIN='91d67434c797044b14bd9fd8a472af25ebf0b905a607acc943bc4775582a90e1'
NS='JonesRec.Holonomic.TerminalFirstDifferenceCommon811'
PRODUCTS='JonesRec.Holonomic.TerminalFirstDifferenceProducts811'
DIRECTORY=ROOT/'lean/JonesRec/Holonomic/TerminalFirstDifferenceCommon811'

def main():
 assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==PIN
 assert hashlib.sha256(NEW.read_bytes()).hexdigest()==NEW_PIN
 assert hashlib.sha256(COMMON.read_bytes()).hexdigest()==COMMON_PIN
 old=json.loads(SOURCE.read_text());new=json.loads(NEW.read_text());j=json.loads(COMMON.read_text());catalog=j['literal_integer_polynomial_catalog']
 atoms={}
 for e in old['literal_fraction_catalog']:
  for f in e['exact_denominator_factor_recipe']['factors']:
   key=json.dumps(f['polynomial']);atoms.setdefault(key,len(atoms))
 entries=[(row['scalar_constraint_row'],e) for row in j['rows'] for e in row['entries']]
 DIRECTORY.mkdir(parents=True,exist_ok=True)
 lines=header(['JonesRec.Holonomic.TerminalFirstDifferenceRecipes811'],NS+'.Data')
 for i,e in enumerate(catalog):
  assert e['id']==i
  r=e['exact_signed_factor_recipe'];unit=Fraction(int(r['unit_numerator']),int(r['unit_denominator']));assert unit.denominator==1
  rebuilt={(0,0,0):unit} if unit else {}
  for f in r['factors']:
   for _ in range(f['multiplicity']):rebuilt=mul(rebuilt,polynomial(f['polynomial']))
  assert rebuilt==polynomial(e['polynomial'])
  lines += [f'def poly{i} : Expr 3 := {circuit(e["polynomial"])}']
 for cid in sorted({e['common_denominator_polynomial_id'] for _,e in entries}):
  recipe=catalog[cid]['exact_signed_factor_recipe'];unit=recipe['unit_numerator'];assert unit in ['1','-1']
  expression=f'({unit} : K)'
  for f in recipe['factors']:
   aid=atoms[json.dumps(f['polynomial'])];assert aid!=14
   expression+=f'*(factorValue v N X {aid})^{f["multiplicity"]}'
  lines += [f'def commonProduct{cid} (v N X : K) : K := {expression}']
 lines += ['end',f'end {NS}.Data'];write(DIRECTORY/'Data.lean',lines)
 manifest=[]
 for k,(row,e) in enumerate(entries):
  cid=e['common_denominator_polynomial_id'];final=e['final_reduced_fraction_id'];qfinal=e['common_over_final_denominator_polynomial_id'];cf=e['cleared_final_numerator_polynomial_id'];ss=e['summands']
  ids=sorted({final}|{s['already_signed_reduced_product_fraction_id'] for s in ss})
  name=f'E{k}';namespace=NS+'.'+name
  imports=[NS+'.Data','JonesRec.Holonomic.FirstFluxCommonDenominator']+[PRODUCTS+'.N'+str(i) for i in ids]
  lines=header(imports,namespace)+['open Data','set_option linter.unusedSimpArgs false']
  polys=sorted({cid,qfinal,cf}|{s['common_over_reduced_denominator_polynomial_id'] for s in ss}|{s['cleared_product_numerator_polynomial_id'] for s in ss})
  # Each denominator and numerator comparison remains a pure polynomial goal.
  terms=[(s['already_signed_reduced_product_fraction_id'],s['common_over_reduced_denominator_polynomial_id'],s['cleared_product_numerator_polynomial_id']) for s in ss]+[(final,qfinal,cf)]
  for n,(fid,qid,nid) in enumerate(terms):
   lines += [f'theorem denominator{n} (v N X : K) :',f'    eval ![v,N,X] {R}.denominator{fid}*eval ![v,N,X] poly{qid}=eval ![v,N,X] poly{cid} := by',f'  simp [{R}.denominator{fid},poly{qid},poly{cid},eval] <;> ring',f'theorem numerator{n} (v N X : K) :',f'    eval ![v,N,X] {R}.numerator{fid}*eval ![v,N,X] poly{qid}=eval ![v,N,X] poly{nid} := by',f'  simp [{R}.numerator{fid},poly{qid},poly{nid},eval] <;> ring']
  cleared=' + '.join('eval ![v,N,X] poly'+str(s['cleared_product_numerator_polynomial_id']) for s in ss) or '(0 : K)'
  lines += ['theorem cleared_sum (v N X : K) :',f'    {cleared}=eval ![v,N,X] poly{cf} := by','  simp ['+','.join('poly'+str(i) for i in {cf}|{s['cleared_product_numerator_polynomial_id'] for s in ss})+',eval] <;> ring',f'theorem common_binding (v N X : K) :',f'    eval ![v,N,X] poly{cid}=commonProduct{cid} v N X := by',f'  simp [poly{cid},commonProduct{cid},TerminalFirstGuards811.factor_binding,eval] <;> ring']
  recipe=catalog[cid]['exact_signed_factor_recipe'];proof=f'(by norm_num : ({recipe["unit_numerator"]} : K) ≠ 0)'
  for f in recipe['factors']:proof=f'mul_ne_zero ({proof}) (pow_ne_zero {f["multiplicity"]} (h.nonzero {atoms[json.dumps(f["polynomial"])]} (by decide)))'
  lines += ['theorem common_regular (v N X : K) (h : Regular v N X) :',f'    eval ![v,N,X] poly{cid} ≠ 0 := by','  rw [common_binding]',f'  unfold commonProduct{cid}',f'  exact {proof}']
  lhs=' + '.join(R+'.value'+str(s['already_signed_reduced_product_fraction_id'])+' v N X' for s in ss) or '(0 : K)'
  lines += ['theorem reduced_sum (v N X : K) (h : Regular v N X) :',f'    {lhs}={R}.value{final} v N X := by',f'  have hD := common_regular v N X h']
  for n,(fid,qid,nid) in enumerate(terms):
   lines += [f'  have hf{n} : {R}.value{fid} v N X=eval ![v,N,X] poly{nid}/eval ![v,N,X] poly{cid} := by',f'    have hb : eval ![v,N,X] {R}.denominator{fid} ≠ 0 := by',f'      rw [{PRODUCTS}.N{fid}.denominator_binding]',f'      exact {PRODUCTS}.N{fid}.denominator_regular v N X h',f'    change eval ![v,N,X] {R}.numerator{fid}/eval ![v,N,X] {R}.denominator{fid} = _',f'    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator{n} v N X),numerator{n}]']
  seen=set();unique=[]
  for n,(fid,_,_) in enumerate(terms):
   if fid not in seen:unique.append('hf'+str(n));seen.add(fid)
  lines += ['  rw ['+','.join(unique)+']']
  if ss:lines += ['  simp only [← add_div]','  rw [cleared_sum]']
  else:lines += ['  rw [← cleared_sum]','  simp']
  lines += ['#print axioms reduced_sum','end',f'end {namespace}']
  if k >= 3:
   # Each pure identity is independently compiled; never retain the full
   # polynomial proof family in the same Lean process.
   body='\n'.join(lines)
   first=body.index('theorem denominator0')
   last=body.index('theorem common_regular')
   blocks=re.findall(r'theorem .*?(?=\ntheorem |\Z)',body[first:last],re.S)
   leafimports=[];exports=[]
   for li,block in enumerate(blocks):
    leaf=f'{name}Leaf{li}';leafns=namespace+'.'+leaf
    decl=re.match(r'theorem (\w+)',block).group(1)
    leaflines=header([NS+'.Data'],leafns)+['open Data',block,f'#print axioms {decl}','end',f'end {leafns}']
    write(DIRECTORY/(leaf+'.lean'),leaflines)
    leafimports.append(NS+'.'+leaf)
    exports.append(f'export {leaf} ({decl})')
   lines=header(imports+leafimports,namespace)+['open Data']+exports+[body[last:]]
  write(DIRECTORY/(name+'.lean'),lines)
  manifest.append({'module':namespace,'source_row':row,'kind':e['kind'],'coordinate':e['coordinate'],'target':final,'summands':[s['already_signed_reduced_product_fraction_id'] for s in ss]})
 Path('/tmp/terminal_first_difference_common_manifest.json').write_text(json.dumps({'source':COMMON_PIN,'entries':manifest,'ann_all_proved':False},indent=2)+'\n')
 print(json.dumps({'source':COMMON_PIN,'polynomials':len(catalog),'entries':len(entries),'ann_all_proved':False}))
if __name__=='__main__':main()
