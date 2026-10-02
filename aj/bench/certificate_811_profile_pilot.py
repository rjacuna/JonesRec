"""Export one exact original color-one source fraction for a Lean profile pilot.
Uses the compact colors4 normalization artifact, never loads colors14 data.
The provenance hash identifies producer input; it is not a Lean source theorem.
"""
import hashlib,json
from pathlib import Path
from sage.all import load, PolynomialRing, QQ
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
p=OUT/'component2_second_normalized_columns_colors4.sobj'
d=load(str(p)); col=next(c for c in d['columns'] if c['color']==1)
f=col['remainder_coefficients'][0]
R=PolynomialRing(QQ,names=('W','H','Y'));W,H,Y=R.gens()
def square(p):
    assert all(e[0]%2==0 and e[1]%2==0 for e in p.dict())
    return R({(e[0]//2,e[1]//2,e[2]):c for e,c in p.dict().items()})
P,D=square(f.numerator()),square(f.denominator())
assert P==W*H-Y and D==W**6*H**3*Y-W**4*H**2
F=R.fraction_field();root=1/F(W**2*H);a=F(W**6*H**3)
c=-1/a;res=(W*H-root)/a
assert F(P)/D==c+res/(Y-root)
def terms(p): return [[list(map(int,e)),str(c)] for e,c in sorted(p.dict().items())]
def rational_terms(f): return dict(numerator=terms(F(f).numerator()),denominator=terms(F(f).denominator()))
fixture=dict(source_artifact=p.name,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
 color=1,coordinate=0,variables=['W=v^2','H=N^2','Y=X3'],numerator=terms(P),denominator=terms(D),
 root=rational_terms(root),quotient=rational_terms(a),constant=rational_terms(c),
 residue=rational_terms(res),negative_pole_orbit_index=2,
 producer_identity_checked=True,source_state_binding_kernel_checked=False,ann_all_proved=False)
q=OUT/'component2_source_profile_color1_coordinate0_pilot.json'
q.write_text(json.dumps(fixture,indent=2)+'\n');print(q)
