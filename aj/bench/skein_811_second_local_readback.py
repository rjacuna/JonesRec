"""Rational scalar coefficient extension of independent original-DAG readback."""
import argparse,ast,hashlib,json,re
from fractions import Fraction
from pathlib import Path
import certificate_811_physical_second_local_classes_lean_readback as core
from certificate_811_physical_second_local_readback import times,plus,scale,ONE
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def read_literal(source):
 values={};variables={n:{tuple(int(i==j) for i in range(4)):Fraction(1)} for j,n in enumerate(['v','N','Y','Z'])}
 def walk(n):
  if isinstance(n,ast.Constant) and type(n.value) is int:return scale(ONE,Fraction(n.value))
  if isinstance(n,ast.Name):
   if n.id in variables:return variables[n.id]
   if n.id in values:return values[n.id]
   raise ValueError('unknown literal variable')
  if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return scale(walk(n.operand),Fraction(-1))
  if isinstance(n,ast.BinOp):
   if isinstance(n.op,ast.Add):return plus(walk(n.left),walk(n.right))
   if isinstance(n.op,ast.Mult):return times(walk(n.left),walk(n.right))
   if isinstance(n.op,ast.Div) and isinstance(n.right,ast.Constant) and type(n.right.value) is int and n.right.value>0:return scale(walk(n.left),Fraction(1,n.right.value))
   if isinstance(n.op,ast.Pow) and isinstance(n.right,ast.Constant) and type(n.right.value) is int and n.right.value>=0:
    value=ONE
    for _ in range(n.right.value):value=times(value,walk(n.left))
    return value
  raise ValueError('unsupported polynomial literal')
 for name,raw in re.findall(r'^def ((?:p\d+(?:part\d+)?)|(?:f\d+)) \(v N Y Z : K\) : K := ([^\n]+)$',source,re.M):
  if name in values:raise ValueError('duplicate literal')
  text=re.sub(r': (?:K|ℕ)','',raw);text=re.sub(r'(p\d+part\d+) v N Y Z',r'\1',text).replace('^','**');values[name]=walk(ast.parse(text,mode='eval').body)
 return values
def main():
 ap=argparse.ArgumentParser();ap.add_argument('coordinate',type=int);a=ap.parse_args();mb=(OUT/'actual_physical_e0_second_local_classes_manifest.json').read_bytes()
 if hashlib.sha256(mb).hexdigest()!=core.PIN:raise ValueError('source manifest drift')
 row=next(c for c in json.loads(mb)['classes17'] if c['representative']==a.coordinate);path=Path(row['certificate']['path']);blob=path.read_bytes()
 if hashlib.sha256(blob).hexdigest()!=row['certificate']['sha256']:raise ValueError('source DAG drift')
 sourcepath=ROOT/f'lean/JonesRec/Skein/K811PhysicalSecondLocal{a.coordinate:02d}Data811.lean';source=sourcepath.read_text();data=json.loads(blob);core.read_literal=read_literal;count=core.replay(source,data);reject=0
 changes=[source.replace('def p0 (v N Y Z : K) : K := 0','def p0 (v N Y Z : K) : K := 1',1),source.replace('def originalNode0 (v N Y Z : K) : K := 0','def originalNode0 (v N Y Z : K) : K := 1',1)]
 scalar=re.search(r'/\((\d+) : K\)',source)
 if scalar:
  start,end=scalar.span(1);changes.append(source[:start]+str(int(scalar[1])+1)+source[end:])
 for bad in changes:
  if bad==source:raise ValueError('ineffective mutation')
  try:core.replay(bad,data)
  except ValueError:reject+=1
  else:raise AssertionError('literal or DAG mutation accepted')
 result=dict(schema='811.second.local.rational.scalar.independent.readback.v1',coordinate=a.coordinate,polynomials_and_factors_checked=count,original_dag_nodes_checked=len(data['rational_circuit_nodes']),signed_terms_checked=len(data['signed_final_terms']),mutation_rejections=reject,pinned_original_artifact_sha256=hashlib.sha256(blob).hexdigest(),lean_data_sha256=hashlib.sha256(sourcepath.read_bytes()).hexdigest(),actual_local_source_binding_proved=False,ann_all_proved=False)
 (OUT/f'skein_811_second_local{a.coordinate:02d}_independent_readback.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':main()
