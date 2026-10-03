"""Independent readback of original symmetry rows 8,9,20,21.

Decode the small Lean integer polynomials with Python AST; compare exact
signed raw fractions and all source selectors to the pinned original ledger.
This does not import a renderer, use Sage, or evaluate an endpoint connection.
"""
import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
BASE=ROOT/'out/holonomic_source/parallel_811'
NAME='actual_integrated_lower_symmetry_char0_recipe.json'
PIN='9ce001413134a3c449707c60e224cbb96cb4f877edce026bdc484f65f8c06e85'
raw=(BASE/NAME).read_bytes()
assert hashlib.sha256(raw).hexdigest()==PIN
original=json.loads(raw)
path=ROOT/'lean/JonesRec/Holonomic/LowerSymmetryFourCoefficients811.lean'
source=path.read_text()
ids=[0,65,66,68,71,72]
rows=[8,9,20,21]
recipes=[r for r in original['recipes'] if r['row'] in rows]
assert [r['row'] for r in recipes]==rows

def add(a,b,sgn=1):
 c=dict(a)
 for m,q in b.items():c[m]=c.get(m,0)+sgn*q
 return {m:q for m,q in c.items() if q}
def mul(a,b):
 c={}
 for m,q in a.items():
  for n,r in b.items():
   k=tuple(x+y for x,y in zip(m,n));c[k]=c.get(k,0)+q*r
 return {m:q for m,q in c.items() if q}
def decode(node):
 if isinstance(node,ast.Constant):return {(0,0):Fraction(node.value)} if node.value else {}
 if isinstance(node,ast.Name):return {((1,0) if node.id=='v' else (0,1)):Fraction(1)}
 if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub):return {m:-q for m,q in decode(node.operand).items()}
 assert isinstance(node,ast.BinOp),ast.dump(node)
 if isinstance(node.op,ast.Add):return add(decode(node.left),decode(node.right))
 if isinstance(node.op,ast.Sub):return add(decode(node.left),decode(node.right),-1)
 if isinstance(node.op,ast.Mult):return mul(decode(node.left),decode(node.right))
 assert isinstance(node.op,ast.Pow) and isinstance(node.right,ast.Constant)
 result={(0,0):Fraction(1)}
 for _ in range(node.right.value):result=mul(result,decode(node.left))
 return result

def vector(name):
 text=re.search(r'^def '+name+r'[^\n]*:=\s*!\[([^\]]+)\]',source,re.M).group(1)
 return [int(x) for x in text.split(',')]

def polyvector(name):
 text=re.search(r'^def '+name+r'[^\n]*:=\s*!\[([^\]]+)\]',source,re.M).group(1)
 return [decode(ast.parse(x.strip().replace('^','**'),mode='eval').body) for x in text.split(',')]

polys=0
for name,key in [('literalNumerator','numerator'),('literalDenominator','denominator')]:
 got=polyvector(name)
 assert len(got)==len(ids)
 for value,fid in zip(got,ids):
  expected={}
  for powers,num,den in original['literal_fraction_catalog'][fid][key]:
   assert powers[2]==0
   expected[tuple(powers[:2])]=Fraction(num)/Fraction(den)
  assert value==expected,(name,fid)
  changed=dict(value);changed[(0,0)]=changed.get((0,0),0)+1
  assert changed!=expected
  polys+=1

assert vector('originalRowID')==rows
assert vector('primitiveIndex')==[4,5,10,11]
for i,rec in enumerate(recipes):
 assert not rec['canonical_full16_upper'] and not rec['original_terminal12_upper']
 assert not rec['exact_terminal_Hgen4_multiplier']
 assert rec['actual_quotient130']==[[vector('quotientFirst')[i],ids[0]],[vector('quotientSecond')[i],ids[3]]]
 assert rec['negative_lower32']==[[vector(name)[i],ids[j]] for name,j in
   [('lowerClosed',1),('lowerTop',2),('lowerOtherClosed',4),('lowerOtherTop',5)]]
 assert rec['original_second_primitive44']==[[vector('closedColumn')[i],69],[vector('topColumn')[i],70]]
 lhs,rhs=rec['lhs_source_moment'],rec['rhs_source_moment']
 assert lhs['first_volume_incident']==vector('incidentIndex')[i]
 assert lhs['actual_first44_column']==vector('closedColumn')[i]
 assert rhs['actual_first44_column']==vector('swappedColumn')[i]
 assert lhs['second_shape_index']==0 and rhs['second_shape_index']==1
 assert vector('closedColumn')[i]==4*vector('incidentIndex')[i]+vector('closedTail')[i]
 assert vector('topColumn')[i]==4*vector('incidentIndex')[i]+vector('topTail')[i]
 assert vector('directIndex')[i] in [2,6]
report={'schema':'811_lower_symmetry_four_readback_v1','input_sha256':{NAME:PIN},
 'lean_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'original_rows':rows,
 'original_fraction_ids':ids,'raw_signed_polynomials_checked':polys,
 'coefficient_mutations_rejected':polys,'original_coupled_pointers_checked':24,
 'original_primitive_pointers_checked':8,'actual_volume_geometry_rows_checked':4,
 'all_four_original_terminal_blocks_empty':True,'singular_weighted_endpoint_evaluated':False,
 'actual_source_relation_is_kernel_proof':True,'ann_all_proved':False,'status':'passed'}
(BASE/'actual_lower_symmetry_four_readback.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
