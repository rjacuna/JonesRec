"""Bind original nested F leaves in a local certificate to genuine source flux.
No cancellation or nonzero assumptions: original coefficient fractions are retained.
"""
import pathlib,json,re,argparse,hashlib
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--representative',type=int,required=True);args=ap.parse_args();rep=args.representative
 mp=O/'actual_physical_e0_second_local_classes_manifest.json';assert hashlib.sha256(mp.read_bytes()).hexdigest()=='8493370960e44b23da499b3f566365f68c1e9eac1ece26c4281387ddd7dd717b'
 manifest=json.loads(mp.read_text());entry=next(x for x in manifest['classes17'] if x['representative']==rep);cert=json.loads(pathlib.Path(entry['certificate']['path']).read_text())
 cp=pathlib.Path(entry['certificate']['path']);assert hashlib.sha256(cp.read_bytes()).hexdigest()==entry['certificate']['sha256']
 tp=O/'actual_physical_e0_second_primitive_canonical_top.json';assert hashlib.sha256(tp.read_bytes()).hexdigest()=='37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df'
 top=json.loads(tp.read_text());ci={};coeffs={}
 for r in top['original_nested_F14']:
  for part in ['numerator','denominator']:
   for term in r['original_nested_expression'][part]:
    key=json.dumps(term['coefficient'],sort_keys=True,separators=(',',':'))
    if key not in ci:ci[key]=len(ci);coeffs[ci[key]]=term['coefficient']
 datafiles=list((R/'lean/JonesRec').rglob(f'*Local{rep:02d}Data811.lean'));assert len(datafiles)==1,datafiles
 data=datafiles[0];text=data.read_text();fullns=re.search(r'^namespace (\S+)',text,re.M)[1];module=str(data.relative_to(R/'lean')).replace('/','.').removesuffix('.lean')
 ptext=(R/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveData811.lean').read_text();nodes={n['id']:n for n in cert['rational_circuit_nodes']};aliases={}
 for n in nodes.values():
  ptr=n.get('source_pointer',{})
  if ptr.get('key','').startswith('original_nested_F44_catalog14'):
   key=json.dumps(n['original_signed_pair'],sort_keys=True,separators=(',',':'));assert key in ci;aliases[n['id']]=ci[key]
 ns=f'JonesRec.Skein.K811PhysicalLocal{rep:02d}PrimitiveAliases';lines=[f'import {module}','import JonesRec.Holonomic.PhysicalSecondPrimitiveData811',f'namespace {ns}',f'open {fullns}','open Holonomic.PhysicalSecondPrimitiveData811','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]']
 def parts(src,root):return [root]+re.findall(r'^def ('+root+r'part\d+) ',src,re.M)
 for node,coef in aliases.items():
  n=nodes[node];defs=[f'originalNode{node}']+parts(text,f'p{n["raw_numerator"]}')+parts(text,f'p{n["raw_denominator"]}')+[f'originalCoefficient{coef}']+parts(ptext,f'coefficientNumerator{coef}')+parts(ptext,f'coefficientDenominator{coef}')
  lines += [f'theorem coefficient_node{node} (v N Y Z : K) : originalNode{node} v N Y Z = originalCoefficient{coef} v N Y Z := by',f'  simp only [{",".join(defs)}]','  all_goals (congr 1 <;> ring)',f'#print axioms coefficient_node{node}']
 def reach(i):
  n=nodes[i];result={i}
  for k in ['left','right','input']:
   if k in n:result|=reach(n[k])
  return result
 count=0
 for node,n in nodes.items():
  if n['kind']!='divide':continue
  rr=reach(node);leafs=[nodes[i] for i in rr if 'source_pointer' in nodes[i]]
  if not leafs or any(not x['source_pointer']['key'].startswith('original_nested_F44_catalog14') for x in leafs):continue
  fids={int(re.search(r'\[(\d+)\]',x['source_pointer']['key'])[1]) for x in leafs};assert len(fids)==1;fid=fids.pop();shifts={nodes[i]['shifted'] for i in rr if nodes[i]['kind']=='integrated_monomial'};assert len(shifts)==1;shift=shifts.pop()
  ops=[f'originalNode{i}' for i in sorted(rr) if i not in aliases];coeffids=sorted({aliases[i] for i in rr if i in aliases});defs=ops+[f'coefficient_node{i}' for i in rr if i in aliases]+[f'originalPrimitive{fid}',f'primitiveNumerator{fid}',f'primitiveDenominator{fid}']
  expansions=[]
  for c in coeffids:expansions +=[f'originalCoefficient{c}']+parts(ptext,f'coefficientNumerator{c}')+parts(ptext,f'coefficientDenominator{c}')
  lines +=[f'theorem primitive_node{node} (v N Y Z : K) : originalNode{node} v N Y Z = originalPrimitive{fid} v N {"(v^2*Y)" if shift else "Y"} Z := by',f'  simp only [{",".join(defs)}]',f'  simp only [{",".join(expansions)}]','  ring',f'#print axioms primitive_node{node}'];count+=1
 lines +=['end',f'end {ns}'];p=R/f'lean/JonesRec/Skein/K811PhysicalLocal{rep:02d}PrimitiveAliases.lean';p.write_text('\n'.join(lines)+'\n');print(json.dumps(dict(path=str(p),coefficient_aliases=len(aliases),primitive_aliases=count)))
if __name__=='__main__':main()
