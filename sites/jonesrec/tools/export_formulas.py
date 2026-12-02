"""Export literature formulas whose chirality agrees with the atlas values."""
import csv
import json
import re
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path

import database_knotinfo
from sage.all import LaurentPolynomialRing, QQ

from export_objects import asset, laurent, parse_poly, read_database
from jonesrec._jones_evaluation import takata_parameters, takata_weights

R = LaurentPolynomialRing(QQ, 'a')
a = R.gen()
F = R.fraction_field()
MASBAUM = ['Masbaum, Theorems 3.2 and 5.1', 'https://arxiv.org/abs/math/0306345']
MORTON = ['Morton’s formula, as stated by Hikami and Lovejoy', 'https://arxiv.org/abs/1409.6243']


@lru_cache(maxsize=None)
def factorial(n):
    return R.one() if n == 0 else factorial(n - 1) * (a**n - a**(-n)) / (a - a**-1)


def twist(k, p):
    total = sum((-1)**j * a**(2*p*j*(j+1)) *
                F((a**(2*j+1) - a**(-2*j-1)) / (a-a**-1)) /
                (factorial(k+j+1)*factorial(k-j)) for j in range(k+1))
    return R(a**(k*(k+3)//2) * total * factorial(k) / (a-a**-1)**k)


def torus(n, s, t):
    # j is twice the summation index in Morton's formula.
    total = R.zero()
    for j in range(1-n,n,2):
        exponent = s*t*(j*j+1-n*n)//2
        total += a**(exponent-(s+t)*j+1) - a**(exponent-(s-t)*j-1)
    return R(F(total)/(a**n-a**(-n)))


def expected(poly):
    return R({2*e: c for e,c in laurent(poly).dict().items()})


def habiro_sum(n, coefficients):
    total, product = R.zero(), R.one()
    for k in range(n):
        total += coefficients[k] * product
        i = k+1
        product *= a**(2*n) + a**(-2*n) - a**(2*i) - a**(-2*i)
    return total


TWO_BRIDGE = [
    'Lovejoy and Osburn, Theorem 2.1',
    'https://arxiv.org/pdf/1903.05060#page=7',
]
INVERSE = [
    r'C(k)=\sum_{j=1}^{k+1}\frac{J(j)}{\prod_{\substack{1\le i\le k+1\\i\ne j}}(x_j-x_i)}',
    r'x_j=q^j+q^{-j}',
]


@lru_cache(maxsize=None)
def pochhammer(n):
    return R.one() if n==0 else pochhammer(n-1)*(1-a**(2*n))


def takata(n,l,t):
    signs, exponent = takata_weights(l,t,n)
    total = F.zero()
    for seq in combinations_with_replacement(range(n),len(signs)):
        changes = tuple(v-u for u,v in zip((0,*seq),seq))
        m = seq[-1]
        denominator = pochhammer(n-m-1)
        for v in changes:
            denominator *= pochhammer(v)
        sign = (-1)**sum(v for v,s in zip(changes,signs) if s==1)
        total += sign*a**(2*exponent(changes))*pochhammer(n-1)*pochhammer(m)/denominator
    return R(total)


@lru_cache(maxsize=None)
def main():
    twists = {}
    for p in range(-5,6):
        if p:
            cs = [twist(k,p) for k in range(5)]
            for sign in (1,-1):
                values = [R(c(a**sign)) for c in cs]
                twists[habiro_sum(2,values)] = p, sign, values
    # Check the twist formula on more colors whenever the atlas has them.
    result = {}
    source = next(Path(database_knotinfo.__file__).parent.rglob('knotinfo_data_complete.csv'))
    with read_database('jonesrec.sqlite') as db, source.open() as handle:
        rows = csv.DictReader(handle,delimiter='|')
        next(rows)
        for row in rows:
            knot = row['name']
            if not 0 < int(row['crossing_number']) <= 10:
                continue
            stored = list(db.execute('SELECT n,value FROM honest WHERE knot=? AND n<=5 ORDER BY n',(knot,)))
            values = {n: expected(parse_poly(v)) for n,v in stored}
            values.setdefault(2,expected(row['jones_polynomial'].replace('t','q').strip()))
            record = {}
            # These are the twist knots through ten crossings, in Rolfsen notation.
            if knot in {'3_1','4_1','5_2','6_1','7_2','8_1','9_2','10_1'} and values[2] in twists:
                p, sign, cs = twists[values[2]]
                assert all(habiro_sum(n,cs) == v for n,v in values.items()), knot
                c = ('1' if abs(p)==1 and cs[1]==1 else
                     r'(-1)^k q^{%sk(k+3)/2}' % ('-' if cs[1]==-a**-4 else '')) if abs(p)==1 else (
                    r'\frac{a^{k(k+3)/2}[k]!}{(a-a^{-1})^k}'
                    r'\sum_{j=0}^{k}\frac{(-1)^j a^{2p j(j+1)}[2j+1]}{[k+j+1]![k-j]!}')
                definitions = [] if abs(p)==1 else [
                    rf'p={p},\quad a=q^{{{sign}/2}},\quad [r]=\frac{{a^r-a^{{-r}}}}{{a-a^{{-1}}}}',
                    r'[r]!=\prod_{i=1}^r[i]']
                weight = '' if c == '1' else c
                product = r'\prod_{i=1}^k(q^n+q^{-n}-q^i-q^{-i})'
                record['C'] = [['C(k)='+c, *definitions], MASBAUM]
                if abs(p) == 1:
                    jones = r'J(n)=\sum_{k=0}^{n-1}' + weight + r'\,' + product
                else:
                    # Put the product before the inner sum so its scope is clear.
                    jones = (r'J(n)=\sum_{k=0}^{n-1}' + product
                             + r'\left[' + weight + r'\right]')
                record['J'] = [[jones, *definitions], MASBAUM]
            match = re.fullmatch(r'torus knot T\((\d+),(\d+)\)',row['geometric_type'])
            if match and 'J' not in record:
                s,t = map(int,match.groups())
                mirror = 1 if torus(2,s,t)==values[2] else -1
                assert all(torus(n,s,t)(a**mirror) == v for n,v in values.items()), knot
                record['J'] = [[
                    r'J(n)=\frac{q^{st(1-n^2)/4}}{q^{n/2}-q^{-n/2}}'
                    r'\sum_{j=-(n-1)/2}^{(n-1)/2}'
                    r'\left(q^{stj^2-(s+t)j+1/2}-q^{stj^2-(s-t)j-1/2}\right)',
                    rf'(s,t)=({s*mirror},{t})'], MORTON]
                assert all(torus(n,s*mirror,t) == v for n,v in values.items()), knot
                record['C'] = [[
                    *INVERSE, *record['J'][0]], MORTON]
            if row['two_bridge_notation'].strip():
                l,t = json.loads(row['two_bridge_notation'])
                t %= l
                if t % 2 == 0:
                    t = l-t
                v = takata(2,l,t)
                mirror = 1 if v == values[2] else -1
                assert v(a**mirror) == values[2], (knot,l,t,v,values[2])
                if 3 in values:
                    assert takata(3,l,t)(a**mirror) == values[3], knot
                record = {'jonesNote': TWO_BRIDGE, 'evaluator': takata_parameters(l,t,mirror)}
                if match:
                    s,u = map(int,match.groups())
                    mirror = 1 if torus(2,s,u)==values[2] else -1
                    assert all(torus(n,s*mirror,u)==v for n,v in values.items()), knot
                    record['evaluator'] = dict(method='torus', s=s*mirror, t=u)
            elif match and record:
                record['evaluator'] = dict(method='torus', s=s*mirror, t=t)
            if record:
                result[knot] = record
    asset('', 'formulas', result)
    presentations = {knot: record['evaluator'] for knot, record in result.items() if 'evaluator' in record}
    (Path(__file__).resolve().parents[3] / 'jonesrec/formula_presentations.json').write_text(
        json.dumps(presentations, separators=(',', ':')) + '\n')
    print('Verified literature formulas for', ', '.join(result))


if __name__ == '__main__':
    main()
