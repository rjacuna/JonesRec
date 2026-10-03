#!/usr/bin/env python3
"""Bounded signed future-mask times original Et comparisons.

Import raw F and Et coefficients. Cancel each product by exact polynomial
multiplication witnesses before assembling at most three fractions per column.
"""
import argparse,hashlib,json
from pathlib import Path
from certificate_811_physical_second_primitive_top_lean import ROOT,parse,mul,divide,expr,emit_poly,header
BASE=ROOT/'out/holonomic_source/parallel_811';DIR=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveTopCoefficients811'
NS='JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811'
QNS='PhysicalSecondPrimitiveTopQuotients811'
PINS={'actual_physical_e0_second_primitive_canonical_top_common_v2.json':'e4fbb42e3d852811b0d7ac3f5bd579df2fb8aa852906dfb343648f0c1384fe02','actual_physical_e0_second_primitive_canonical_top.json':'37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df','actual_terminal_original_canonical_recovery_readback.json':'09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc'}
def load(name):
 b=(BASE/name).read_bytes()
 if name in PINS:assert hashlib.sha256(b).hexdigest()==PINS[name]
 return json.loads(b)
def add(a,b):
 c=dict(a)
 for e,x in b.items():c[e]=c.get(e,0)+x
 return{k:v for k,v in c.items()if v}
def key(p):return tuple(sorted(parse(p).items()))
def write(p,s,check):
 if check:assert p.read_text()==s,'byte regeneration changed '+str(p)
 elif not p.exists() or p.read_text()!=s:p.write_text(s)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
 base=load('actual_physical_e0_second_primitive_canonical_top.json');full=load('actual_terminal_original_canonical_recovery_readback.json')
 common=load('actual_physical_e0_second_primitive_canonical_top_common_v2.json');C=common['polynomial_catalog'];FC=common['fraction_catalog']
 cmap={(e['row'],e['column']):e['original_fraction_id']for e in full['original_Et44x12_sparse']}
 # Canonical top literals retain the original base signed pairs, even when
 # the common future target chooses the simultaneous opposite unit.
 def intern(p):
  for i,raw in enumerate(C):
   if parse(raw)==p:return i
  C.append([[list(e),str(x.numerator),str(x.denominator)]for e,x in sorted(p.items())]);return len(C)-1
 for j,r in enumerate(common['comparisons12']):
  sd=r['regularized_future_endpoint'];original=base['canonical_top12_comparisons'][j]['canonical_top_fraction']
  pn,pd=parse(original['numerator']),parse(original['denominator'])
  q=divide(parse(C[sd['common_denominator']]),pd)
  assert q is not None and mul(pn,q)==parse(C[sd['target_cleared_numerator']])
  FC.append({'numerator':intern(pn),'denominator':intern(pd)})
  sd['target_fraction']=len(FC)-1;sd['target_quotient']=intern(q)
 ecat=full['original_fraction_catalog4'];prodids={};products=[];colprods=[]
 for r in common['comparisons12']:
  ts=[]
  for t in r['regularized_future_endpoint']['terms']:
   if t['F_catalog_id']==11:continue
   k=(t['F_catalog_id'],cmap[t['Et_row'],t['Et_column']],t['fraction_id'])
   if k not in prodids:prodids[k]=len(products);products.append(k)
   ts.append((prodids[k],t))
  colprods.append(ts)
 assert len(products)==16
 etaN=mul(mul(parse([[[2,0,0,0],'1','1'],[[0,0,0,0],'-1','1']]),parse([[[2,0,0,0],'1','1'],[[0,0,0,0],'-1','1']])),parse([[[0,2,0,0],'1','1'],[[2,4,0,0],'1','1']]))
 etaD=parse([[[2,2,0,0],'1','1'],[[0,0,0,0],'-1','1']])
 dl=header([f'JonesRec.Holonomic.{QNS}','JonesRec.Holonomic.TerminalOriginalTensor811'],NS+'.Data')
 dl+=['open Recon.PolynomialCircuit','structure Regular (v N Z : K) : Prop where',f'  primitive : {QNS}.Data.Regular v N (v^2*N^2) Z','  terminal : TerminalFirstRecipes811.Regular v N 1','  lower : TerminalOriginalTensor811.Data.lowerPole v N Z≠0']
 defs={}
 for name,p in [('etaNumerator',etaN),('etaDenominator',etaD)]:defs[name]=emit_poly(dl,name,p)
 dl+=['def etaValue (v N Z : K) : K := etaNumerator v N 1 Z/etaDenominator v N 1 Z']
 usedpolys={i for r in common['comparisons12']for i in [r['regularized_future_endpoint']['common_denominator'],r['regularized_future_endpoint']['target_quotient'],r['regularized_future_endpoint']['target_cleared_numerator']]+[t[k]for t in r['regularized_future_endpoint']['terms']for k in ['common_denominator_quotient','cleared_numerator']]}
 for _,_,fid in products:usedpolys.update(FC[fid].values())
 for r in common['comparisons12']:usedpolys.update(FC[r['regularized_future_endpoint']['target_fraction']].values())
 for r in common['comparisons12']:usedpolys.update(i for i,m in r['regularized_future_endpoint']['exact_common_denominator_factor_recipe']['factors'])
 for i in sorted(usedpolys):defs[f'poly{i}']=emit_poly(dl,f'poly{i}',parse(C[i]))
 rawspec=[]
 for p,(f,e,fid)in enumerate(products):
  pn,pd=FC[fid]['numerator'],FC[fid]['denominator'];fv=base['original_nested_F14'][f]['future_quotient_fraction'];ev=ecat[e]['original_fraction4']
  rawnum=mul(mul(etaN,parse(fv['numerator'])),parse(ev['numerator']));rawden=mul(mul(etaD,parse(fv['denominator'])),parse(ev['denominator']))
  cancel=divide(rawden,parse(C[pd]));assert cancel is not None and mul(parse(C[pn]),cancel)==rawnum
  defs[f'cancellation{p}']=emit_poly(dl,f'cancellation{p}',cancel)
  dl.append(f'def productValue{p} (v N Z : K) : K := poly{pn} v N 1 Z/poly{pd} v N 1 Z')
  rawspec.append((f,e,fid,pn,pd,cancel))
 for j,r in enumerate(common['comparisons12']):
  s=r['regularized_future_endpoint'];f=FC[s['target_fraction']];dl.append(f'def targetValue{j} (v N Z : K) : K := poly{f["numerator"]} v N 1 Z/poly{f["denominator"]} v N 1 Z')
  pr='*'.join(['('+s['exact_common_denominator_factor_recipe']['unit_numerator']+' : K)']+[f'poly{i} v N 1 Z ^ {m}'for i,m in s['exact_common_denominator_factor_recipe']['factors']]);dl.append(f'def commonProduct{j} (v N Z : K) : K := {pr}')
  for i,m in s['exact_common_denominator_factor_recipe']['factors']:
   if f'poly{i}' not in defs:defs[f'poly{i}']=emit_poly(dl,f'poly{i}',parse(C[i]))
 dl+=['def canonicalTop12 (v N Z : K) : Fin 12 → K := !['+','.join(f'targetValue{j} v N Z'for j in range(12))+']','end',f'end {NS}.Data']
 outputs={'Data.lean':'\n'.join(dl)+'\n'}
 gl=header([f'JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data'],NS+'.Guards')
 gl+=['open Data',f'open {QNS}', 'theorem eta_binding (v N Z : K) :','    PhysicalSecondPrimitiveTopRational811.rationalTopFactor v N=etaValue v N Z := by',f'  unfold PhysicalSecondPrimitiveTopRational811.rationalTopFactor etaValue',f'  congr 1 <;> simp only [{",".join(defs["etaNumerator"]+defs["etaDenominator"])}] <;> ring','theorem eta_denominator_ne (v N Z : K) (h : Regular v N Z) : etaDenominator v N 1 Z≠0 := by','  have hm : v*N-1≠0 := by simpa [PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom7,PhysicalSecondPrimitiveTopQuotients811.Data.atom7part0,sub_eq_add_neg,add_comm] using h.primitive.nonzero 7','  have hp : v*N+1≠0 := by simpa [PhysicalSecondPrimitiveTopQuotients811.Data.atom,PhysicalSecondPrimitiveTopQuotients811.Data.atom8,PhysicalSecondPrimitiveTopQuotients811.Data.atom8part0,add_comm] using h.primitive.nonzero 8','  have he : etaDenominator v N 1 Z=(v*N-1)*(v*N+1) := by',f'    simp only [{",".join(defs["etaDenominator"])}] <;> ring','  rw [he]; exact mul_ne_zero hm hp']
 gl+=['#print axioms eta_binding','#print axioms eta_denominator_ne','end',f'end {NS}.Guards'];outputs['Guards.lean']='\n'.join(gl)+'\n'
 for p,(f,e,fid,pn,pd,cancel)in enumerate(rawspec):
  ll=header([f'JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards',f'JonesRec.Holonomic.TerminalOriginalTensor811.F{e}','JonesRec.Holonomic.FirstFluxCommonDenominator'],NS+f'.P{p}')
  ll+=['open Data Recon.PolynomialCircuit']
  qf=base['original_nested_F14'][f]['future_quotient_fraction']
  qdefs=[]
  for typ in ['Numerator','Denominator']:
   pref=f'{QNS}.Data.future{typ}{f}';n=len(qf[typ.lower()]);qdefs +=[pref]+[pref+'part'+str(k//16)for k in range(0,n,16)]
  etdefs=[f'TerminalOriginalTensor811.Data.originalNumerator{e}',f'TerminalOriginalTensor811.Data.originalDenominator{e}','eval','hZ','Matrix.cons_val_zero','Matrix.cons_val_one','Matrix.cons_val_succ','Int.cast_ofNat','Int.cast_neg','Int.cast_one']
  eta_defs=defs['etaNumerator']+defs['etaDenominator'];cd=defs[f'cancellation{p}'];den_defs=defs[f'poly{pd}'];num_defs=defs[f'poly{pn}']
  rawN=f'(etaNumerator v N 1 Z*{QNS}.Data.futureNumerator{f} v N 1 Z)*eval ![v,N,N^2,Z] TerminalOriginalTensor811.Data.originalNumerator{e}'
  rawD=f'(etaDenominator v N 1 Z*{QNS}.Data.futureDenominator{f} v N 1 Z)*eval ![v,N,N^2,Z] TerminalOriginalTensor811.Data.originalDenominator{e}'
  ll +=[f'theorem denominator_product (v N Z : K) : poly{pd} v N 1 Z*cancellation{p} v N 1 Z={rawD} := by','  have hZ : (![v,N,N^2,Z] : Fin 4 → K) 3=Z := rfl',f'  simp only [{",".join(den_defs+cd+eta_defs+qdefs+etdefs)}] <;> ring',f'theorem numerator_product (v N Z : K) : poly{pn} v N 1 Z*cancellation{p} v N 1 Z={rawN} := by','  have hZ : (![v,N,N^2,Z] : Fin 4 → K) 3=Z := rfl',f'  simp only [{",".join(num_defs+cd+eta_defs+qdefs+etdefs)}] <;> ring',f'theorem raw_denominator_ne (v N Z : K) (h : Regular v N Z) : {rawD} ≠ 0 := by',f'  exact mul_ne_zero (mul_ne_zero (Guards.eta_denominator_ne v N Z h) ({QNS}.F{f}.future_denominator_ne v N Z h.primitive)) (TerminalOriginalTensor811.F{e}.denominator_regular v N (N^2) Z h.terminal h.lower)',f'theorem product_denominator_ne (v N Z : K) (h : Regular v N Z) : poly{pd} v N 1 Z≠0 := by',f'  have hraw := raw_denominator_ne v N Z h','  intro hz',f'  have hprod := denominator_product v N Z','  rw [hz,zero_mul] at hprod','  exact hraw hprod.symm',f'theorem product_binding (v N Z : K) (h : Regular v N Z) :',f'    PhysicalSecondPrimitiveTopRational811.rationalTopFactor v N*{QNS}.Data.futureValue{f} v N 1 Z*TerminalOriginalTensor811.Data.originalValue{e} v N (N^2) Z=productValue{p} v N Z := by','  rw [Guards.eta_binding]',f'  simp only [etaValue,{QNS}.Data.futureValue{f},TerminalOriginalTensor811.Data.originalValue{e}]','  rw [div_mul_div_comm,div_mul_div_comm]',f'  have hf := FirstFluxCommonDenominator.fraction (poly{pn} v N 1 Z) (poly{pd} v N 1 Z) (cancellation{p} v N 1 Z) ({rawD}) (product_denominator_ne v N Z h) (raw_denominator_ne v N Z h) (denominator_product v N Z)',f'  rw [productValue{p},hf,numerator_product]','#print axioms product_binding','end',f'end {NS}.P{p}']
  outputs[f'P{p}.lean']='\n'.join(ll)+'\n'
 # Common denominators use only Q-guard atoms and terminal chart atoms3,7.
 atommap={
 ((0,1,0,0),1):('q',1),((1,0,0,0),1):('q',2)}
 qatom_exprs={1:{(0,1,0,0):1},2:{(1,0,0,0):1},3:{(0,0,0,0):-1,(2,1,0,0):1},4:{(0,0,0,0):1,(2,1,0,0):1},5:{(0,0,0,0):-1,(4,2,0,1):1}}
 texprs={3:{(0,0,0,0):1,(2,0,0,0):-1,(4,2,0,0):1},7:{(0,0,0,0):1,(0,2,0,0):-1,(2,2,0,0):-1,(4,4,0,0):1}}
 for j,r in enumerate(common['comparisons12']):
  ts=colprods[j];s=r['regularized_future_endpoint'];den=s['common_denominator'];tn=FC[s['target_fraction']]['numerator'];td=FC[s['target_fraction']]['denominator'];tq=s['target_quotient'];tc=s['target_cleared_numerator']
  ll=header([f'JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.P{p}'for p,_ in ts]+['JonesRec.Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Guards','JonesRec.Holonomic.FirstFluxCommonDenominator'],NS+f'.C{j}')
  ll+=['open Data']
  guards=[]
  for i,m in s['exact_common_denominator_factor_recipe']['factors']:
   p=parse(C[i]);match=None
   for a,v in qatom_exprs.items():
    if p==v:match=('q',a)
   for a,v in texprs.items():
    if p==v:match=('t',a)
   assert match is not None
   typ,a=match;name=f'hfactor{i}'
   ll +=[f'  -- Factor polynomial{ i } is an original primitive/terminal factor.']
   guards.append((i,m,typ,a,name))
  ll+=[f'theorem common_denominator_ne (v N Z : K) (h : Regular v N Z) : poly{den} v N 1 Z≠0 := by']
  for i,m,typ,a,name in guards:
   ll +=[f'  have {name} : poly{i} v N 1 Z≠0 := by']
   if typ=='q':
    ll +=[f'    simpa [{",".join(defs[f"poly{i}"])},{QNS}.Data.atom,{QNS}.Data.atom{a},{QNS}.Data.atom{a}part0] using h.primitive.nonzero {a}']
   else:
    ll +=[f'    have hh := h.terminal.nonzero {a} (by decide)',f'    rw [TerminalFirstGuards811.factor_binding] at hh',f'    simpa [{",".join(defs[f"poly{i}"])},sub_eq_add_neg,add_assoc] using hh']
  ll +=[f'  have he : poly{den} v N 1 Z=commonProduct{j} v N Z := by',f'    simp only [{",".join(defs[f"poly{den}"]+sum([defs[f"poly{i}"]for i,_,_,_,_ in guards],[]))},commonProduct{j}] <;> ring','  rw [he]',f'  unfold commonProduct{j}']
  pr=f'(by norm_num : ({s["exact_common_denominator_factor_recipe"]["unit_numerator"]} : K) ≠ 0)'
  for i,m,_,_,name in guards:pr=f'mul_ne_zero ({pr}) (pow_ne_zero {m} {name})'
  ll +=[f'  exact {pr}']
  for a,(p,t)in enumerate(ts):
   pf=FC[products[p][2]];pd=pf['denominator'];pn=pf['numerator'];q=t['common_denominator_quotient'];cn=t['cleared_numerator']
   ll +=[f'theorem denominator{a} (v N Z : K) : poly{pd} v N 1 Z*poly{q} v N 1 Z=poly{den} v N 1 Z := by',f'  simp only [{",".join(defs[f"poly{pd}"]+defs[f"poly{q}"]+defs[f"poly{den}"])}] <;> ring',f'theorem numerator{a} (v N Z : K) : poly{pn} v N 1 Z*poly{q} v N 1 Z=poly{cn} v N 1 Z := by',f'  simp only [{",".join(defs[f"poly{pn}"]+defs[f"poly{q}"]+defs[f"poly{cn}"])}] <;> ring']
  ll +=[f'theorem target_denominator (v N Z : K) : poly{td} v N 1 Z*poly{tq} v N 1 Z=poly{den} v N 1 Z := by',f'  simp only [{",".join(defs[f"poly{td}"]+defs[f"poly{tq}"]+defs[f"poly{den}"])}] <;> ring',f'theorem target_numerator (v N Z : K) : poly{tn} v N 1 Z*poly{tq} v N 1 Z=poly{tc} v N 1 Z := by',f'  simp only [{",".join(defs[f"poly{tn}"]+defs[f"poly{tq}"]+defs[f"poly{tc}"])}] <;> ring']
  cleared=' + '.join(f'poly{t["cleared_numerator"]} v N 1 Z'for _,t in ts) or '(0 : K)'
  ll +=[f'theorem cleared_sum (v N Z : K) : {cleared}=poly{tc} v N 1 Z := by',f'  simp only [{",".join(sum([defs[f"poly{t["cleared_numerator"]}"]for _,t in ts],[])+defs[f"poly{tc}"])}] <;> ring']
  lhs=' + '.join(f'productValue{p} v N Z'for p,_ in ts)or '(0 : K)'
  ll +=[f'theorem reduced_sum (v N Z : K) (h : Regular v N Z) : {lhs}=targetValue{j} v N Z := by','  have hD := common_denominator_ne v N Z h']
  for a,(p,t)in enumerate(ts):
   pf=FC[products[p][2]];pd=pf['denominator'];pn=pf['numerator'];q=t['common_denominator_quotient'];cn=t['cleared_numerator']
   ll +=[f'  have e{a} := FirstFluxCommonDenominator.fraction (poly{pn} v N 1 Z) (poly{pd} v N 1 Z) (poly{q} v N 1 Z) (poly{den} v N 1 Z) (P{p}.product_denominator_ne v N Z h) hD (denominator{a} v N Z)',f'  rw [numerator{a}] at e{a}']
  if td==den:ll +=[f'  have hT : poly{td} v N 1 Z≠0 := hD']
  else:ll +=[f'  have hT : poly{td} v N 1 Z≠0 := by','    intro hz','    have he := target_denominator v N Z','    rw [hz,zero_mul] at he','    exact hD he.symm']
  ll +=[f'  have et := FirstFluxCommonDenominator.fraction (poly{tn} v N 1 Z) (poly{td} v N 1 Z) (poly{tq} v N 1 Z) (poly{den} v N 1 Z) hT hD (target_denominator v N Z)','  rw [target_numerator] at et']
  ll +=[f'  simp only [{",".join([f"productValue{p}"for p,_ in ts]+[f"targetValue{j}"])}]']
  ll +=['  rw ['+','.join([f'e{a}'for a in range(len(ts))]+['et'])+']','  all_goals simp only [← add_div]']
  if ts:ll +=['  all_goals rw [cleared_sum]']
  else:ll +=[f'  all_goals simp only [{",".join(defs[f"poly{tc}"])},zero_div]']
  ll +=['#print axioms reduced_sum','end',f'end {NS}.C{j}'];outputs[f'C{j}.lean']='\n'.join(ll)+'\n'
 DIR.mkdir(parents=True,exist_ok=True)
 for name,s in outputs.items():write(DIR/name,s,args.check)
 manifest={'products':[{ 'id':p,'F_id':f,'Et_original_id':e,'common_fraction_id':fid,'cancellation_monomials':len(cancel)}for p,(f,e,fid,pn,pd,cancel)in enumerate(rawspec)],'column_products':[[p for p,t in ts]for ts in colprods],'common_v2_sha256':hashlib.sha256((BASE/'actual_physical_e0_second_primitive_canonical_top_common_v2.json').read_bytes()).hexdigest(),'kernel_complete':False}
 write(ROOT/'out/holonomic_source/parallel_811/physical_second_primitive_top_coefficients_lean_manifest.json',json.dumps(manifest,indent=2)+'\n',args.check)
 print(json.dumps({'rendered_files':len(outputs),'product_leaves':len(products),'column_leaves':12,'max_cancel_monomials':max(len(x[-1])for x in rawspec),'common_v2_sha256':manifest['common_v2_sha256'],'kernel_complete':False,'exact_byte_regeneration':args.check}))
if __name__=='__main__':main()
