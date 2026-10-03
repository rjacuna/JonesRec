"""Bind actual reusable constant-incident coordinates to frozen bank indices."""
import json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
    p=OUT/'actual_integrated_third_core_eliminator_families.json'
    sha=hashlib.sha256(p.read_bytes()).hexdigest()
    if sha!='b5bc2bee947bd0fc87916336fce5b3e5cb35d969b64b4bcf749f3e5d2ad9036a':raise ArithmeticError('immutable coefficient bank changed')
    x=json.loads(p.read_text());base=x['rows'][1]['coordinates'][1];families=[]
    for ri,col,sel,zr in [(1,1,[6,28],2),(5,9,[14,34],10),(6,9,[14,34],12)]:
        rec=x['rows'][ri]['coordinates'][col]
        if not all(rec[k]==base[k] for k in ['selected_recipe','linear_recipe','zero_recipe','target']):raise ArithmeticError('recipe family differs')
        for k,i in enumerate(sel):
            if dict(x['rows'][ri]['selected'])[i]!=rec['selected_recipe'][k][0]:raise ArithmeticError('selected ordering')
        if dict(x['rows'][ri]['zero'])[zr]!=rec['zero_recipe'][0][0]:raise ArithmeticError('zero-source ordering')
        families.append(dict(row=ri,column=col,selected_rows=sel,zero_row=zr))
    report=dict(schema='811.actual.constant.incident.family.readback.v1',source_sha256=sha,recipes_identical=True,families=families,kernel_checked=False,ann_all_proved=False)
    (OUT/'actual_integrated_third_constant_family_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
