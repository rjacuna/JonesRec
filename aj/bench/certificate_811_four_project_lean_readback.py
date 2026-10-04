"""Read generated Lean literals back independently and compare exact coefficients."""
import re,json,hashlib
from collections import deque
from pathlib import Path
from sage.all import load
root=Path(__file__).resolve().parents[2];folder=root/'out/qholo/811_color2_moving_pole_consumer_root';bank=root/'lean/JonesRec/Skein/K811Color2MovingPoleSecondProjectionData811'
p=load(str(folder/'second_four_projection.sobj'));b=load(str(folder/'second_four_projection_boundaries.sobj'));r=load(str(folder/'second_four_projection_primitives.sobj'))
entries=list(p['selected_row'])+list(r['linear'])+list(r['reciprocal'])+list(b['lower44'])+list(b['upper44'])
K=p['selected_row'].base_ring();P=K.ring();v,N,Z=P.gens();factors=[v,N,v**2*N-1,v**2*N+1,v**3*N**2-1,v**3*N**2+1,v**4*N**2+1,Z,v*N-1,v*N+1,2*Z-1]
text=(bank/'Denominators.lean').read_text();den={}
for name,unit in re.findall(r'def denominator(\d+) .*? := \((\d+) : K\)',text):
 powers=list(map(int,re.search(r'def powers'+name+r' .*?!\[([^\]]+)\]',text).group(1).split(',')))
 product=P(int(unit))
 for f,e in zip(factors,powers):product*=f**e
 den[int(name)]=product
def parse(tokens):
 t=tokens.popleft()
 if t!='(':return t
 out=[]
 while tokens[0]!=')':out.append(parse(tokens))
 tokens.popleft()
 return out
def evaluate(node):
 if isinstance(node,str):return P(int(node))
 if len(node)==1:return evaluate(node[0])
 op=node[0]
 if op=='.int':return evaluate(node[1])
 if op=='.var':return P.gen(int(evaluate(node[1])))
 if op=='.add':return evaluate(node[1])+evaluate(node[2])
 if op=='.mul':return evaluate(node[1])*evaluate(node[2])
 if op=='.pow':return evaluate(node[1])**int(evaluate(node[2]))
 raise ValueError(op)
seen=set();hashes={}
for file in sorted(bank.glob('Batch*.lean')):
 text=file.read_text();hashes[file.name]=hashlib.sha256(file.read_bytes()).hexdigest()
 for num,src in re.findall(r'^def numerator(\d+) : Expr 3 := (.+)$',text,re.M):
  i=int(num);d=int(re.search(r'def coefficient'+num+r' .*?/denominator(\d+)',text).group(1))
  value=K(evaluate(parse(deque(re.findall(r'\(|\)|[^\s()]+',src)))))/den[d]
  assert value==entries[i],i
  assert i not in seen;seen.add(i)
assert seen==set(range(306))
report={'status':'generated_lean_coefficients_read_back_exactly','entries':len(seen),'denominators':len(den),'batch_sha256':hashes,'kernel_identity_binding':False}
(folder/'second_projection_lean_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'entries':len(seen),'denominators':len(den)}),flush=True)
