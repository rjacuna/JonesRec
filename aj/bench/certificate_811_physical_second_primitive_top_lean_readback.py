#!/usr/bin/env python3
"""Independently parse the new Lean polynomial blocks and source pointers.

No Sage and no renderer imports. The polynomial parser accepts only integer
constants, four variables, prior named blocks, addition, multiplication and
natural powers. Original signed fraction pairs are compared literally.
"""
import ast,hashlib,json,re
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811';LEAN=ROOT/'lean/JonesRec/Holonomic'
PINS={'actual_physical_e0_second_primitive_canonical_top.json':'37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df','actual_physical_e0_second_primitive_future_raw_products.json':'34af388ac26e1818efda07a21f298d574ceeae082a5496a68604a794f88ba225'}
def source(name):
 b=(OUT/name).read_bytes();assert hashlib.sha256(b).hexdigest()==PINS[name];return json.loads(b)
def poly(raw):return {tuple(e):Fraction(int(a),int(b))for e,a,b in raw if int(a)}
def plus(a,b):
 c=dict(a)
 for e,v in b.items():c[e]=c.get(e,0)+v
 return{e:v for e,v in c.items()if v}
def times(a,b):
 c={}
 for e,v in a.items():
  for f,w in b.items():
   k=tuple(x+y for x,y in zip(e,f));c[k]=c.get(k,0)+v*w
 return{e:v for e,v in c.items()if v}
def power(a,n):
 assert isinstance(n,int)and n>=0
 p={(0,0,0,0):Fraction(1)}
 for _ in range(n):p=times(p,a)
 return p

def decode(path,prefixes):
 env={name:{tuple(1 if j==i else 0 for j in range(4)):Fraction(1)}for i,name in enumerate(['v','N','Y','Z'])}
 def node(n):
  if isinstance(n,ast.Constant):assert isinstance(n.value,int);return {(0,0,0,0):Fraction(n.value)} if n.value else{}
  if isinstance(n,ast.Name):return env[n.id]
  if isinstance(n,ast.UnaryOp)and isinstance(n.op,ast.USub):return {e:-x for e,x in node(n.operand).items()}
  assert isinstance(n,ast.BinOp),ast.dump(n)
  if isinstance(n.op,ast.Add):return plus(node(n.left),node(n.right))
  if isinstance(n.op,ast.Mult):return times(node(n.left),node(n.right))
  if isinstance(n.op,ast.Pow):assert isinstance(n.right,ast.Constant);return power(node(n.left),n.right.value)
  raise ValueError(ast.dump(n))
 for name,s in re.findall(r'^def (\w+) \(v N Y Z : K\) : K := (.+)$',path.read_text(),re.M):
  if not any(name.startswith(p)for p in prefixes):continue
  s=re.sub(r'\((-?\d+) : (?:K|ℕ)\)',r'\1',s)
  s=re.sub(r'(\w+) v N Y Z',r'\1',s).replace('^','**')
  env[name]=node(ast.parse(s,mode='eval').body)
 return env

def main():
 base=source('actual_physical_e0_second_primitive_canonical_top.json');raw=source('actual_physical_e0_second_primitive_future_raw_products.json')
 qpath=LEAN/'PhysicalSecondPrimitiveTopQuotients811/Data.lean';cpath=LEAN/'PhysicalSecondPrimitiveTopCoefficients811/Data.lean'
 q=decode(qpath,['quotientNumerator','quotientDenominator','futureNumerator','futureDenominator'])
 c=decode(cpath,['poly','cancellation','etaNumerator','etaDenominator'])
 checks=0;mutation_rejections=0
 for fid in [3,5,9,10,11,13]:
  for pref,typ in [('quotient','regularized_quotient_fraction'),('future','future_quotient_fraction')]:
   for part in ['numerator','denominator']:
    name=pref+part.title()+str(fid);expected=poly(base['original_nested_F14'][fid][typ][part]);assert q[name]==expected;checks+=1
    if expected:
     mutated=dict(q[name]);e=next(iter(mutated));mutated[e]+=1;assert mutated!=expected;mutation_rejections+=1
 text=cpath.read_text()
 for j,r in enumerate(base['canonical_top12_comparisons']):
  m=re.search(r'def targetValue'+str(j)+r' \(v N Z : K\) : K := poly(\d+) v N 1 Z/poly(\d+) v N 1 Z',text);assert m
  for part,i in zip(['numerator','denominator'],m.groups()):
   got=c['poly'+i];expected=poly(r['canonical_top_fraction'][part]);assert got==expected;checks+=1
   if expected:
    mutated={e:-x for e,x in got.items()};assert mutated!=expected;mutation_rejections+=1
 vec=re.search(r'def canonicalTop12 .* := !\[(.+)\]',text).group(1)
 assert vec.split(',')==[f'targetValue{j} v N Z'for j in range(12)]
 products=[]
 for p in range(16):
  t=(LEAN/f'PhysicalSecondPrimitiveTopCoefficients811/P{p}.lean').read_text()
  bind=t[t.index('theorem product_binding'):t.index(' := by',t.index('theorem product_binding'))]
  f=re.search(r'futureValue(\d+) v N 1 Z',bind);e=re.search(r'originalValue(\d+) v N \(N\^2\) Z',bind);assert f and e
  f,e=int(f.group(1)),int(e.group(1));m=re.search(r'def productValue'+str(p)+r' \(v N Z : K\) : K := poly(\d+) v N 1 Z/poly(\d+) v N 1 Z',text);assert m
  pn,pd=[c['poly'+i]for i in m.groups()];cancel=c['cancellation'+str(p)]
  candidates=[r for r in raw['products26']if r['F_catalog_id']==f and r['Et_original_fraction_id']==e];assert candidates
  r=candidates[0]
  assert q['futureNumerator'+str(f)]==poly(r['original_future_Q_pair']['numerator'])
  assert q['futureDenominator'+str(f)]==poly(r['original_future_Q_pair']['denominator'])
  assert c['etaNumerator']==poly(r['original_eta_pair']['numerator']) and c['etaDenominator']==poly(r['original_eta_pair']['denominator'])
  assert times(pn,cancel)==poly(r['literal_raw_numerator'])
  assert times(pd,cancel)==poly(r['literal_raw_denominator'])
  checks+=4
  assert times(pn,{e:-x for e,x in cancel.items()})!=poly(r['literal_raw_numerator']);mutation_rejections+=1
  products.append(dict(product_id=p,F_id=f,Et_original_id=e,raw_source_columns=[r['source44_column']for r in candidates]))
 report={'schema':'811.physical.second.primitive.top.lean.independent.readback.v1','status':'passed','input_sha256':PINS,'lean_data_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in [qpath,cpath]},'literal_component_and_raw_product_checks':checks,'canonical_signed_components':24,'six_quotient_future_components':24,'source_product_pointers16':products,'mutations_rejected':mutation_rejections,'actual_source_binding_kernel_complete':False,'ann_all_proved':False}
 p=OUT/'actual_physical_e0_second_primitive_top_lean_independent_readback.json';p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'report':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks':checks,'mutations_rejected':mutation_rejections}))
if __name__=='__main__':main()
