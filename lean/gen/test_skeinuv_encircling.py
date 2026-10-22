"""Exact planar-matching checks for a genuine encircling meridian.

Reuse only the independent planar oracle definitions from the serial check;
do not execute its test suite or use its recoupling formulas.
"""
import ast
import hashlib
import json
from pathlib import Path
from fractions import Fraction

ROOT=Path(__file__).resolve().parents[2]
ORACLE=ROOT/'lean/gen/test_skeinuv_serial_native.py'
tree=ast.parse(ORACLE.read_text(),filename=str(ORACLE))
body=[]
for node in tree.body:
    if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='checks' for t in node.targets):break
    body.append(node)
ns={'__file__':str(ORACLE),'__name__':'encircling_planar_oracle'}
exec(compile(ast.Module(body=body,type_ignores=[]),str(ORACLE),'exec'),ns)

checks=[]
for parameter in (Fraction(2),Fraction(-2),Fraction(3,2)):
    ns['A']=parameter;ns['DELTA']=-(parameter**2+parameter**-2)
    for name in ('identity','cup','generator','delta','jw','vertex','cross'):
        ns[name].cache_clear()
    identity,cup,cap,jw,cross,vertex=(ns[k] for k in ('identity','cup','cap','jw','cross','vertex'))
    for positive in (True,False):
        def loop(n):
            braid=cross(n+1,0,n,1,positive).then(cross(n+1,0,1,n,positive))
            return cup(n,n).then(braid.right(1)).then(cap(n,n))
        for n in range(6):
            eigen=-(parameter**(2*n+2)+parameter**(-2*n-2))
            actual=jw(n).then(loop(n)).then(jw(n))
            assert actual==jw(n).scale(eigen),(parameter,positive,n)
            ch=ns['g'].label(n)
            runtime=-ns['g'].power(ch+ch+2)-1/ns['g'].power(ch+ch+2)
            qp=ns['QQ'](parameter.numerator)/ns['QQ'](parameter.denominator)
            value=runtime.numerator()(qp,1,1)/runtime.denominator()(qp,1,1)
            assert Fraction(int(value.numerator()),int(value.denominator()))==eigen,(parameter,n,value,eigen)
            checks.append({'kind':'projector','A':str(parameter),'positive':positive,'color':n})
        for n in range(4):
            for i in range(n+1):
                assert cup(n,i).then(loop(n+2))==loop(n).then(cup(n,i))
                assert loop(n+2).then(cap(n,i))==cap(n,i).then(loop(n))
                checks.append({'kind':'cup_cap_naturality','A':str(parameter),'positive':positive,'width':n,'position':i})
        for a in range(3):
            for b in range(3):
                for c in range(abs(a-b),a+b+1,2):
                    vtx=vertex(a,b,c)
                    eigen=-(parameter**(2*c+2)+parameter**(-2*c-2))
                    assert vtx.then(loop(a+b))==vtx.scale(eigen),(a,b,c)
                    # Repeated physical loops, not repeated scalar substitution.
                    repeated=vtx
                    for j in range(4):
                        assert repeated==vtx.scale(eigen**j)
                        repeated=repeated.then(loop(a+b))
                    checks.append({'kind':'vertex','A':str(parameter),'positive':positive,'left':a,'right':b,'root':c})

sources=[ORACLE,Path(__file__).resolve(),ROOT/'twobridge/symbolic_fusion_runtime/generic.py',
         ROOT/'twobridge/symbolic_fusion_runtime/run.py',
         ROOT/'twobridge/symbolic_fusion_runtime/weight_batches.py',
         ROOT/'twobridge/symbolic_fusion_runtime/resident.py']
receipt={'status':'passed','exact_planar_cases':len(checks),'parameters':['2','-2','3/2'],
         'orientations':['positive','negative'],'repeated_loop_powers':[0,1,2,3],
         'oracle':'Exact independent noncrossing-matching composition, with JW recursion, cups, caps and two physical cable crossings. No 6j coefficients or eigenvalue assumptions.',
         'cases':checks,'source_hashes':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}
(ROOT/'lean/validation/skeinuv-encircling-sage-2026-10-20.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('ENCIRCLING_PASS',len(checks),'exact planar cases')
