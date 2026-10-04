"""Bounded remaining old-flux terminal bindings, using packed large local crosses."""
import pathlib,subprocess,json,hashlib
R=pathlib.Path(__file__).resolve().parents[2]
def pin(p):b=p.read_bytes();return dict(path=str(p.relative_to(R)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 receipts=[]
 for c in range(7,12):
  subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_old_flux_aliases.py'),'--column',str(c),'--retain-original-flux'],check=True,cwd=R)
  subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_split.py'),'OldFlux',str(c),'--chunk','1'],check=True,cwd=R)
  d=json.loads((R/'out/holonomic_source/parallel_811/actual_physical_e0_second_terminal_coefficient12.json').read_text());top=json.loads((R/'out/holonomic_source/parallel_811/actual_physical_e0_second_primitive_canonical_top.json').read_text());schema=json.loads((R/'out/holonomic_source/parallel_811/actual_physical_e0_second_primitive_source_schema.json').read_text());fm=dict(schema['original_F44_sparse32'])
  for k,e in enumerate([x for x in d['comparisons12'][c]['original_sparse_products']if x['role']=='old_flux']):
   f=fm[e['source44_column']]
   if len(top['original_nested_F14'][f]['original_flat_fraction']['numerator'])>=60:subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_packed_product.py'),str(c),str(k)],check=True,cwd=R)
  mp=R/f'out/qholo/skein_811_terminal_oldflux{c:02d}_split_manifest.json';md=json.loads(mp.read_text());md['product_modules']=[pin(R/x['path'])for x in md['product_modules']];md['packed_cross_producer']=pin(R/'aj/bench/skein_811_terminal_packed_product.py');md['large_crosses_use_packed_kernel']=True;mp.write_text(json.dumps(md,indent=2)+'\n')
  subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_split_gate.py'),str(mp.relative_to(R))],check=True,cwd=R);receipts.append(pin(mp.with_name(mp.stem.replace('_manifest','_lean_receipt')+'.json')))
 p=R/'out/qholo/skein_811_terminal_oldflux07_11_lean_receipt.json';p.write_text(json.dumps(dict(schema='811.terminal.oldflux.remaining.kernel.receipt.v1',receipts=receipts,controller=pin(pathlib.Path(__file__).resolve()),kernel_passed=True,standard_axioms_only=True,terminal_coefficient_complete=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)),flush=True)
if __name__=='__main__':main()
