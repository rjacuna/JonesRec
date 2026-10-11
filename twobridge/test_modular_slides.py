"""Replay complete quantum slide polynomials against independent raw inputs."""
import json
from pathlib import Path
from sage.all import GF,PolynomialRing
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from six_three_trace_inputs import RUN
from six_three_modular_slides import apply_loop,specialize_rules

path=ROOT/'aj/data/six_three_modular_slides_053f257fd90c57dd.json'
data=json.loads(path.read_text());field,A=specialize_rules(data['prime'],data['parameter'])
X=PolynomialRing(field,'u');u=X.gen();Y=PolynomialRing(X,'y');y=Y.gen();store=Store(DEFAULT_DB)
for side in ('left','right'):
    for j in range(6):
        ref=store.get(RUN,'reconstruction',f'{side}:{j}');raw=store.get(ref['task'],'result',0)
        expected=sum(field(c)*A**e*u**(i//2)*y**k for e,i,k,c in raw)
        assert Y(data['rows'][f'{side}:{j}'])==expected
for j in range(12):
    p=Y(data['rows'][f'right:{j}'])-Y(data['rows'][f'left:{j}'])
    assert p.degree()==7+j and p[7+j].degree()==0 and p[7+j][0]
# A constant core eigenvalue must be the identity after F and inverse F.
from mixed_fusion_tree import KL
for u0 in range(5):
    for a in range(5):
        for b in range(5):
            colors=(u0,a,b,1)
            for i in range(abs(u0-a),u0+a+1,2):
                for j in range(abs(i-b),i+b+1,2):
                    state=(i,j,j+1)
                    assert apply_loop(colors,{state:field(1)},1,2,lambda e:field(1))=={state:field(1)}
print('PASS twelve whole-polynomial independent slide comparisons, twelve unit pivots, and two-object F-inverse checks')
