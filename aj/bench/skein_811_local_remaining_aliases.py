"""Bind the non-F immutable local leaves to the actual literal row/source basis."""
import pathlib,json,re,argparse,hashlib
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/holonomic_source/parallel_811'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--representative',required=True,type=int);args=ap.parse_args();rep=args.representative
 mp=O/'actual_physical_e0_second_local_classes_manifest.json';assert hashlib.sha256(mp.read_bytes()).hexdigest()=='8493370960e44b23da499b3f566365f68c1e9eac1ece26c4281387ddd7dd717b';m=json.loads(mp.read_text());e=next(x for x in m['classes17'] if x['representative']==rep);cp=pathlib.Path(e['certificate']['path']);assert hashlib.sha256(cp.read_bytes()).hexdigest()==e['certificate']['sha256'];a=json.loads(cp.read_text())
 df=list((R/'lean/JonesRec').rglob(f'*Local{rep:02d}Data811.lean'));assert len(df)==1;d=df[0];text=d.read_text();dns=re.search(r'^namespace (\S+)',text,re.M)[1];dm=str(d.relative_to(R/'lean')).replace('/','.').removesuffix('.lean')
 mr=O/'actual_physical_e0_second_selected_M_actual_matrix_recipe.json';assert hashlib.sha256(mr.read_bytes()).hexdigest()=='85db4155824d7ae1335c46bd19938e24ecc5598a3bccd3eb2ac3f37621bb9d58';matrix=json.loads(mr.read_text());fids=sorted({x['original_M_fraction_id'] for x in matrix['selected_M86']});fmap={x:i for i,x in enumerate(fids)}
 fc=(R/'lean/JonesRec/Skein/K811PhysicalFirstCompactAliases.lean').read_text()
 lines=[f'import {dm}','import JonesRec.Skein.K811PhysicalFirstCompactAliases','import JonesRec.Skein.K811PhysicalOffset1Literals','import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data','import JonesRec.Holonomic.ThirdSourceMoments811',f'namespace JonesRec.Skein.K811PhysicalLocal{rep:02d}RemainingAliases',f'open {dns}','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K]']
 def pdefs(src,ns,i):return [ns+f'.p{i}']+[ns+'.'+z for z in re.findall(r'^def (p'+str(i)+r'part\d+) ',src,re.M)]
 count=0
 for n in a['rational_circuit_nodes']:
  if n['kind']!='original_fraction':continue
  ptr=n['source_pointer'];key=ptr['key'];node=n['id'];nodeexpr=f'originalNode{node} v N Y Z' if re.search(r'^def originalNode'+str(node)+r' ',text,re.M) else f'originalNodes v N Y Z {node}'
  defs=([f'{dns}.originalNode{node}'] if nodeexpr.startswith('originalNode'+str(node)+' ') else [f'{dns}.originalNodes','Matrix.cons_val'])+pdefs(text,dns,n['raw_numerator'])+pdefs(text,dns,n['raw_denominator'])
  if key.startswith('original_nested_F44_catalog14'):continue
  if 'comparisons3[' in key:
   kind=int(re.search(r'comparisons3\[(\d+)\]',key)[1]);target=f'K811PhysicalFirstCompactAliases.compact{kind} v N Y Z';comp=re.search(r'def compact'+str(kind)+r'.*:= (\S+)\.originalNode(\d+)',fc);ons=comp[1];oid=int(comp[2]);ot=(R/f'lean/JonesRec/Skein/{ons}.lean').read_text();ps=re.search(r'def originalNode'+str(oid)+r'.*:= \(p(\d+).*\)/\(p(\d+)',ot);assert ps
   defs +=[f'K811PhysicalFirstCompactAliases.compact{kind}',f'{ons}.originalNode{oid}']+pdefs(ot,ons,int(ps[1]))+pdefs(ot,ons,int(ps[2]))
  elif key.startswith('literal_fraction_catalog['):
   fid=int(re.search(r'\[(\d+)\]',key)[1]);target=f'Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction{fid}'
   defs +=[f'K811PhysicalOffset1Literals.fraction{fid}',f'K811PhysicalOffset1Literals.numerator{fid}',f'K811PhysicalOffset1Literals.denominator{fid}','Recon.RationalCircuit.eval','Matrix.cons_val','div_eq_mul_inv']
  elif key.startswith('literal_four_shapes['):
   sid=int(re.search(r'\[(\d+)\]',key)[1]);target=f'Holonomic.ThirdSourceMoments811.literalShape v N Y {sid}';defs +=['Holonomic.ThirdSourceMoments811.literalShape','Holonomic.ThirdSourceMoments811.literalNumerator','Holonomic.ThirdSourceMoments811.literalDenominator','Matrix.cons_val']
  elif key.startswith('literal_coefficient_catalog['):
   fid=int(re.search(r'\[(\d+)\]',key)[1]);value=fmap[fid];target=f'Holonomic.PhysicalSecondSelectedM811.Data.value{value} v N Y Z';defs +=[f'Holonomic.PhysicalSecondSelectedM811.Data.value{value}',f'Holonomic.PhysicalSecondSelectedM811.Data.numerator{value}',f'Holonomic.PhysicalSecondSelectedM811.Data.denominator{value}']
  else:raise AssertionError(key)
  lines +=[f'theorem leaf_node{node} (v N Y Z : K) : {nodeexpr} = {target} := by',f'  simp only [{",".join(defs)}]','  all_goals (congr 1 <;> ring)',f'#print axioms leaf_node{node}'];count+=1
 lines +=['end',f'end JonesRec.Skein.K811PhysicalLocal{rep:02d}RemainingAliases'];p=R/f'lean/JonesRec/Skein/K811PhysicalLocal{rep:02d}RemainingAliases.lean';p.write_text('\n'.join(lines)+'\n');print(json.dumps(dict(path=str(p),non_F_aliases=count)))
if __name__=='__main__':main()
