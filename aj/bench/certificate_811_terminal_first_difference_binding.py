#!/usr/bin/env python3
"""Literal reduced four-state fractions for bounded kernel comparisons."""
import hashlib,json
from fractions import Fraction
from pathlib import Path
from certificate_811_terminal_first_binding import ROOT,circuit,polynomial
from certificate_lean_original_readback import mul
from certificate_811_terminal_first_shift import SOURCE,PIN,header,write
NEW=ROOT/'out/holonomic_source/parallel_811/actual_integrated_terminal_first_difference4_recipe_char0.json'
NEW_PIN='b87870687210acb31b3e343a854c19f6b0a8e6e9964c2a0f5bc3ca507a95f124'
NS='JonesRec.Holonomic.TerminalFirstDifferenceRecipes811'
TARGET=ROOT/'lean/JonesRec/Holonomic/TerminalFirstDifferenceRecipes811.lean'

def main():
 if hashlib.sha256(SOURCE.read_bytes()).hexdigest()!=PIN:raise ValueError('Original71 changed')
 if hashlib.sha256(NEW.read_bytes()).hexdigest()!=NEW_PIN:raise ValueError('Difference recipe changed')
 old=json.loads(SOURCE.read_text());new=json.loads(NEW.read_text());factor_ids={}
 for e in old['literal_fraction_catalog']:
  for f in e['exact_denominator_factor_recipe']['factors']:
   key=json.dumps(f['polynomial']);factor_ids.setdefault(key,len(factor_ids))
 assert len(factor_ids)==20
 lines=header(['JonesRec.Holonomic.TerminalFirstGuards811'],NS)
 for i,e in enumerate(new['literal_reduced_fraction_catalog']):
  assert e['id']==i
  for name in ['numerator','denominator']:
   recipe=e['exact_signed_'+name+'_factor_recipe'];unit=Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator']))
   assert unit.denominator==1
   rebuilt={(0,0,0):unit} if unit else {}
   for f in recipe['factors']:
    for _ in range(f['multiplicity']):rebuilt=mul(rebuilt,polynomial(f['polynomial']))
   assert rebuilt==polynomial(e[name])
   lines += [f'def {name}{i} : Expr 3 := {circuit(e[name])}']
  recipe=e['exact_signed_denominator_factor_recipe'];expr=f'({recipe["unit_numerator"]} : K)'
  for f in recipe['factors']:
   fid=factor_ids[json.dumps(f['polynomial'])];assert fid!=14
   expr+=f'*(factorValue v N X {fid})^{f["multiplicity"]}'
  lines += [f'def denominatorProduct{i} (v N X : K) : K := {expr}',f'def value{i} (v N X : K) : K := eval ![v,N,X] numerator{i}/eval ![v,N,X] denominator{i}']
 lines+=['def differenceRow4 (v N X : K) : Fin 2 → Fin 4 → K :=']
 rows=[]
 for row in new['rows']:
  ids=[d['difference_fraction_id'] for d in row['differences4']];rows.append('!['+','.join(f'value{i} v N X' for i in ids)+']')
 lines+=['  !['+','.join(rows)+']','end',f'end {NS}']
 write(TARGET,lines)
 print(json.dumps({'source':NEW_PIN,'catalog_size':31,'path':str(TARGET),'ann_all_proved':False}))
if __name__=='__main__':main()
