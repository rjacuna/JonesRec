"""Read back six identical original source recipes without arithmetic sampling."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
p=OUT/'actual_integrated_third_core_eliminator_families.json';x=json.loads(p.read_text())['rows']
rows=[2,3,7,8,9,10];cols=[5,7,15,17,19,21];selected=[48,50,58,60,62,64]
base=next(c for c in x[2]['coordinates'] if c['column']==5)
results=[]
for r,c,k in zip(rows,cols,selected):
 a=next(z for z in x[r]['coordinates'] if z['column']==c)
 for role in ['target','selected_recipe','linear_recipe','zero_recipe']:
  if a[role]!=base[role]:raise ArithmeticError(('original recipe differs',r,c,role))
 results.append(dict(row=r,column=c,selected_row=k,linear_rows=[c-1,c],zero_rows=[c-1,c]))
report=dict(source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),families=results,original_recipe_literal_equality=True,source_index_bindings_kernel_checked_separately=True,kernel_checked=False,ann_all_proved=False)
(OUT/'actual_integrated_third_R2C5_sixfold_readback.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
