"""Compute/audit the first genuine quantum slide row for 8_11.

python3 twobridge/k811_quantum_slide.py --compute   # several minutes
sage -python twobridge/k811_quantum_slide.py --check

The output is a reduction relation, not a longitude action matrix. Higher
rows require independent basis-link insertions; they are not obtained by
multiplying this row by powers of y.
"""
import argparse
import hashlib
import json
from math import comb
from pathlib import Path
from graph_bracket import Poly,bracket
from le_geometry import as_curve
from slide_geometry import slide
from geometry_certificate import certify_polygon

ROOT=Path(__file__).resolve().parents[1]
TARGET=ROOT/'aj/data/k811_quantum_slide.json'


def encode(p):return [list(k)+[c] for k,c in sorted(p.d.items())]
def decode(rows):return Poly({tuple(row[:4]):row[4] for row in rows})


def ambient(poly):
    out={}
    for (t,a,b,c),coef in poly.d.items():
        n=a+b+c
        for k in range(n+1):
            e=t+4*k-2*n
            out[e]=out.get(e,0)+coef*(-1)**n*comb(n,k)
    return {e:c for e,c in out.items() if c}


def save(left,right):
    row=right-left
    record={
        'schema':'jonesrec.k811-quantum-slide.v1',
        'schubert':[27,17], 'equivalent_user_denominator':8,
        'coefficient_ring':'Z[t,t^-1,x,xprime,y]',
        'coefficient_encoding':['t_exponent','x_exponent','xprime_exponent','y_exponent','integer_coefficient'],
        'geometry':'slide_geometry.slide(27,17), le_geometry.as_curve with perturbation 1/10^11',
        'evaluation':'exact affine-height punctured-disk bracket; R1/R2 and 5000 puncture-preserving R3 moves; frontier contraction',
        'left':encode(left),'right':encode(right),'relation_right_minus_left':encode(row),
        'term_counts':[len(left.d),len(right.d),len(row.d)],
        'leading_y_degree':row.ydeg(),
        'leading_y_coefficient':encode(Poly({k:c for k,c in row.d.items() if k[3]==row.ydeg()})),
        'quantum_longitude_matrix_computed':False,
        'higher_slide_rows_computed':False}
    TARGET.write_text(json.dumps(record,separators=(',',':'))+'\n')
    return record


def check():
    from sage.all import QQ,PolynomialRing
    data=json.loads(TARGET.read_text())
    for points in slide(27,17):certify_polygon(points)
    a,b=decode(data['left']),decode(data['right']);r=decode(data['relation_right_minus_left'])
    assert (b-a).d==r.d
    assert [len(a.d),len(b.d),len(r.d)]==[2762,3709,6471]
    assert r.ydeg()==14
    assert {k:c for k,c in r.d.items() if k[3]==14}=={(143,0,0,14):-1}
    assert ambient(a)==ambient(b)=={-17:1,-13:1}
    R=PolynomialRing(QQ,names=('x','y'));x,y=R.gens()
    actual=sum(c*(-1 if t%2 else 1)*x**(i+j)*y**k for (t,i,j,k),c in r.d.items())
    source=ROOT/'aj/data/character_curves.json'
    character=json.loads(source.read_text())['K811']
    # z=tr(ab); the unadjusted skein y is -tr(ab^-1)=z-x^2.
    phi=sum(c*x**i*(y+x*x)**j for i,j,c in character['coefficients'])
    assert actual==(y+2)*phi
    print('PASS exact quantum row: 6471 terms; leading term -t^143 y^14')
    print('PASS ambient framed-unknot equality and full rank-14 character specialization')
    return hashlib.sha256(TARGET.read_bytes()).hexdigest()


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--compute',action='store_true');parser.add_argument('--check',action='store_true');args=parser.parse_args()
    if args.compute:
        a,b=slide(27,17)
        for points in (a,b):certify_polygon(points,verbose=True)
        left=bracket([as_curve(a)],verbose=True,r3_iterations=5000)
        right=bracket([as_curve(b)],verbose=True,r3_iterations=5000)
        save(left,right)
        print('Saved',TARGET)
    if args.check or not args.compute:check()
