"""Independent sparse-polynomial and actual QQ finite-source readback.

No Sage is imported.  The new rational source coefficient is also checked
against direct finite positive-top/negative-closed sums, including n=0.
"""
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, mul, polynomial, factor_readback

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
SOURCE = OUT/'actual_lower_qbinomial_color_first8_char0.json'
PIN = 'bb4fef8133689d87150f683ee7188c5d78a55700b9bddf0f4a755ddfc2c9856f'
Z = ({}, {(0,0,0):Fraction(1)})
ONE = ({(0,0,0):Fraction(1)}, {(0,0,0):Fraction(1)})


def three(terms):return [[e+[0],a,b] for e,a,b in terms]


def fraction(rec):
    a,b = polynomial(three(rec['numerator'])),polynomial(three(rec['denominator']))
    for name,p in [('numerator',a),('denominator',b)]:
        r = rec['exact_signed_'+name+'_factor_recipe']
        converted = dict(r)
        converted['factors'] = [dict(polynomial=three(f['polynomial']),multiplicity=f['multiplicity']) for f in r['factors']]
        factor_readback(converted,p)
    if not b:raise ValueError('zero source coefficient denominator')
    return a,b


def radd(a,b):
    if not a[0]:return b
    if not b[0]:return a
    return add(mul(a[0],b[1]),mul(b[0],a[1])),mul(a[1],b[1])


def rmul(a,b):
    if not a[0] or not b[0]:return Z
    return mul(a[0],b[0]),mul(a[1],b[1])


def neg(a):return ({e:-c for e,c in a[0].items()},a[1])


def equal(a,b):return mul(a[0],b[1])==mul(b[0],a[1])


def shift(a):
    return tuple({(i+j,j,0):c for (i,j,z),c in p.items()} for p in a)


def dot(row,col):
    result=Z
    for a,b in zip(row,col):result=radd(result,rmul(a,b))
    return result


def evaluate(f,v,n):
    def p(a):return sum((c*v**i*(v**n)**j for (i,j,z),c in a.items()),Fraction(0))
    denominator=p(f[1])
    if not denominator:raise ValueError('actual source coefficient guard fails')
    return p(f[0])/denominator


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError('immutable exact source recipe changed')
    j=json.loads(raw)
    needed={int(i):[fraction(f) for f in row] for i,row in j['original_lower8_color_needed_rows'].items()}
    alpha=[[fraction(f) for f in row] for row in j['alpha3_actual_color2']]
    rows=[[fraction(f) for f in row] for row in j['exact_joint_source_rows']]
    weights=[fraction(f) for f in j['exact_auxiliary_elimination_weights']]
    coefficient=fraction(j['pure_lower8_exact_coefficient'])
    transport=fraction(j['pure_lower8_exact_color_multiplier'])
    outside=fraction(j['outside_color_ratio'])
    D={i:row+[Z,Z] for i,row in needed.items()}
    D[8]=[Z]*8+alpha[0];D[9]=[Z]*8+alpha[1]
    seed=[ONE]+[Z]*7+[neg(ONE),Z]
    expected1=[radd(needed[0][i] if i<8 else Z,neg(alpha[0][i-8]) if i>=8 else Z) for i in range(10)]
    expected2=[dot([shift(f) for f in expected1],[D.get(i,[Z]*10)[k] for i in range(10)]) for k in range(10)]
    for actual,expected in zip(rows,[seed,expected1,expected2]):
        if any(not equal(a,b) for a,b in zip(actual,expected)):
            raise ValueError('literal three-row source relay differs from retained color fractions')
    pure=[Z]*8;pure[5]=ONE;pure[7]=coefficient
    for i in range(10):
        result=dot(weights,[row[i] for row in rows])
        expected=pure[i] if i<8 else Z
        if not equal(result,expected):raise ValueError('pure source auxiliary elimination failed')
    for i in range(8):
        result=radd(needed[5][i],rmul(shift(coefficient),needed[7][i]))
        if not equal(result,rmul(transport,pure[i])):raise ValueError('exact rank1 source color closure failed')
    explicit=({(9,4,0):Fraction(1),(7,4,0):Fraction(-1)},
              {(10,6,0):Fraction(-1),(6,4,0):Fraction(1),(4,2,0):Fraction(1),(0,0,0):Fraction(-1)})
    if not equal(coefficient,explicit):raise ValueError('compact signed self/child coefficient failed')

    # Read the original portable lower44 fractions independently.  This
    # checks the coefficient extraction, including the El source reduction
    # and outside scalar, without the producer's field arithmetic.
    source=j['inputs'][0]
    path=Path(source['path'])
    if hashlib.sha256(path.read_bytes()).hexdigest()!=source['sha256']:
        raise ValueError('original lower44 portable source changed')
    original=json.loads(path.read_text())['lower_transports']['3']['entries']
    def lower_pair(rec):
        def p(terms):
            result={}
            for (i,n,y,z),a,b in terms:result=add(result,{(i,n,0):Fraction(int(a),int(b))})
            return result
        return p(rec['numerator']),p(rec['denominator'])
    def monomial(i,n):return {(i,n,0):Fraction(1)}
    C=add(monomial(6,4),ONE[0],-1);T=add(monomial(4,2),ONE[0],-1)
    E=[[Z]*8 for _ in range(11)]
    groups=j['original_lower8_groups']
    for i,g in enumerate(groups):E[g][i]=ONE
    E[3][1]=E[8][4]=neg(ONE)
    E[3][2]=E[8][6]=(monomial(4,2),C)
    E[9][5]=({e:-c for e,c in C.items()},mul(monomial(2,2),T))
    E[9][6]=(monomial(2,0),T)
    original_checks=0
    for i,row in needed.items():
        M=[lower_pair(original[4*groups[i]][4*k]) for k in range(11)]
        for k,expected in enumerate(row):
            value=dot(M,[e[k] for e in E])
            value=rmul(value,(outside[1],outside[0]))
            if not equal(value,expected):raise ValueError('original lower44/El/outside fraction extraction differs')
            original_checks+=1

    v=Fraction(2)
    @lru_cache(None)
    def qi(m):return (v**m-v**(-m))/(v-1/v)
    @lru_cache(None)
    def fac(m):return Fraction(1) if not m else fac(m-1)*qi(m)
    def channel(alpha,n,k):return sum(((-1)**(j if alpha%2 else 0)*v**(alpha*j*(j+1))*qi(2*j+1)*fac(j+k)/fac(j-k) for j in range(k,n+1)),Fraction(0))
    def top(alpha,n,k=0):
        m=n+1
        return (-1)**(m if alpha%2 else 0)*v**(alpha*m*(m+1))*qi(2*m+1)*fac(m+k)/fac(m-k)
    checks=[]
    for n in range(9):
        moment=Fraction(0)
        for k in range(n+1):
            H=(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
            moment+=H*top(2,n,k)*channel(-1,n,k)*v**2/(v**(2*k+2)-1)
        child=(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2*top(2,n)*top(-1,n)
        f=evaluate(coefficient,v,n)
        if moment+f*child:raise ValueError('new fraction fails independently defined actual QQ finite source')
        checks.append(dict(n=n,finite_self_moment_plus_true_child=0,first_endpoint_retained=True))
    allfractions=[coefficient,transport,outside]+weights+[f for row in rows for f in row]+[f for row in needed.values() for f in row]+[f for row in alpha for f in row]
    for f in allfractions:
        at_zero={}
        for (i,n,z),c in f[1].items():at_zero[(i,0,0)]=at_zero.get((i,0,0),Fraction(0))+c
        if not any(at_zero.values()):raise ValueError('unexpected identically singular N=1 denominator')
    result=dict(schema='actual.lower.first.qbinomial.independent.readback.v1',source_sha256=PIN,
        original_lower44_coefficient_comparisons=original_checks,exact_joint_source_relay_coordinates=30,
        exact_auxiliary_elimination_coordinates=10,exact_rank1_source_color_coordinates=8,
        signed_fraction_factor_pairs=72,actual_QQ_source_checks=checks,
        all72_reduced_denominators_nonzero_polynomials_at_N1=True,
        earlier_conservative_initial_branch_flag_is_guard_obligation_not_evidence_of_a_pole=True,
        kernel_actual_source_binding_complete=False,ann_all_proved=False)
    destination=OUT/'actual_lower_qbinomial_color_first8_readback.json'
    if destination.exists():raise ValueError('preserve completed independent source readback')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':main()
