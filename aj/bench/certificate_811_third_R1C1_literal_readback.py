"""Bind the new factored actual R1/C1 coefficients to the frozen source bank."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
    path=OUT/'actual_integrated_third_core_eliminator_families.json'
    if hashlib.sha256(path.read_bytes()).hexdigest()!='b5bc2bee947bd0fc87916336fce5b3e5cb35d969b64b4bcf749f3e5d2ad9036a':raise ArithmeticError('original packet changed')
    packet=json.loads(path.read_text());row=packet['rows'][1];record=row['coordinates'][1]
    def add(a,b):
        d=a.copy()
        for e,c in b.items():d[e]=d.get(e,0)+c
        return {e:c for e,c in d.items() if c}
    def mul(a,b):
        d={}
        for e,c in a.items():
            for f,k in b.items():
                z=tuple(x+y for x,y in zip(e,f));d[z]=d.get(z,0)+c*k
        return {e:c for e,c in d.items() if c}
    def pp(xs):return {tuple(e):int(c) for e,c in xs}
    def mon(v,n,z,c=1):return {(v,n,z):c}
    def prod(*ps):
        p=mon(0,0,0)
        for q in ps:p=mul(p,q)
        return p
    cs=add(mon(2,2,0),mon(0,0,1,-1));cs2=mul(cs,cs)
    zself=add(mon(2,0,1),mon(0,0,0,-1));zint=add(mon(0,2,0),mon(0,0,1,-1))
    dz=prod(zself,zself,zint);c1=add(mon(2,2,0),mon(0,0,0,-1));c3=add(mon(6,4,0),mon(0,0,0,-1));c2=add(mon(4,2,0),mon(0,0,0,-1))
    expected=[('selected',6,cs2,prod(mon(6,4,0),dz,c1)),('selected',28,prod(mon(0,0,0,-1),cs2,c2),prod(mon(4,2,0),dz,c3,c1)),('zero',2,prod(mon(0,0,1),cs),dz)]
    for role,r,n,d in expected:
        coefficient=dict(row[role])[r]
        if pp(coefficient['numerator'])!=n or pp(coefficient['denominator'])!=d:raise ArithmeticError(('factored coefficient not exact original',role,r))
    if len(record['selected_recipe'])!=2 or record['linear_recipe'] or len(record['zero_recipe'])!=1:raise ArithmeticError('original support')
    for (r,role),item in zip([(6,'selected'),(28,'selected'),(2,'zero')],record['selected_recipe']+record['zero_recipe']):
        if item[0]!=dict(row[role])[r]:raise ArithmeticError('original source ordering')
    result=dict(schema='811.actual.R1C1.factored.literal.readback.v1',source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),actual_source_indices=[6,28,2],factored_coefficient_integer_replays=3,original_source_order_retained=True,kernel_checked=False,ann_all_proved=False)
    dest=OUT/'actual_integrated_third_R1C1_literal_readback.json';dest.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':main()
