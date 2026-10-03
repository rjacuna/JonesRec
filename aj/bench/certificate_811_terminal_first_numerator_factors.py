#!/usr/bin/env python3
"""Keep exact original numerator factors through rational cancellation."""
import hashlib,json
from fractions import Fraction
from certificate_811_terminal_first_shift import ROOT,SOURCE,PIN,header,write
from certificate_811_terminal_first_binding import polynomial,circuit
from certificate_lean_original_readback import mul
NS='JonesRec.Holonomic.TerminalFirstNumeratorFactors811'
TARGET=ROOT/'lean/JonesRec/Holonomic/TerminalFirstNumeratorFactors811.lean'
IDS=[2,3,8,9,10,11,13,48,49,51,52,53,54,65]

def main():
 if hashlib.sha256(SOURCE.read_bytes()).hexdigest()!=PIN:raise ValueError('Recipe changed')
 j=json.loads(SOURCE.read_text());factors={};products={}
 for i in IDS:
  e=j['literal_fraction_catalog'][i];r=e['exact_numerator_factor_recipe']
  unit=Fraction(int(r['unit_numerator']),int(r['unit_denominator']));assert unit.denominator==1
  rebuilt={(0,0,0):unit};expression=f'({unit.numerator} : K)'
  for f in r['factors']:
   key=json.dumps(f['polynomial']);fid=factors.setdefault(key,len(factors))
   expression+=f'*(factor{fid} v N X)^{f["multiplicity"]}'
   for _ in range(f['multiplicity']):rebuilt=mul(rebuilt,polynomial(f['polynomial']))
  assert rebuilt==polynomial(e['numerator'])
  products[i]=expression
 lines=header(['JonesRec.Holonomic.TerminalFirstGuards811'],NS)
 for key,fid in factors.items():
  lines += [f'def factor{fid} (v N X : K) : K := eval ![v,N,X] {circuit(json.loads(key))}']
 for i,expr in products.items():
  lines += [f'def numeratorProduct{i} (v N X : K) : K := {expr}',f'theorem binding{i} (v N X : K) :',f'    eval ![v,N,X] originalNumerator{i}=numeratorProduct{i} v N X := by',f'  simp [originalNumerator{i},numeratorProduct{i},'+','.join('factor'+str(fid) for fid in factors.values())+',eval] <;> ring',f'#print axioms binding{i}']
 lines+=['end',f'end {NS}'];write(TARGET,lines)
 print(json.dumps({'source':PIN,'numerators':IDS,'factors':len(factors),'ann_all_proved':False}))
if __name__=='__main__':main()
