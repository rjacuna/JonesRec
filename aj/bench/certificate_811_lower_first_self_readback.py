"""Independent integer-polynomial and genuine finite q-binomial replay."""
import copy
import hashlib
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, mul, polynomial, factor_readback
from certificate_811_lower_qbinomial_color_readback import ONE, Z, equal, fraction, neg, radd, rmul

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
SOURCE = OUT/'actual_lower_first_self_qbinomial_primitive.json'
PIN = 'f10a0290b946cfb0af7ab7a6cf7fc9c63dad2fda743977dc43cdf62bc7369b6c'


def monomial(a,b=0,c=0):
    return {(a,b,c):Fraction(1)}


def inverse(f):
    if not f[0]:
        raise ValueError('inverting zero quantum expression')
    return f[1],f[0]


def decode(record):
    result = polynomial(record['numerator']),polynomial(record['denominator'])
    if not result[1]:
        raise ValueError('zero primitive denominator')
    factor_readback(record['exact_signed_numerator_factor_recipe'],result[0])
    factor_readback(record['exact_signed_denominator_factor_recipe'],result[1])
    return result


def audit(recipe):
    if recipe['variables'] != ['v','J','W'] or recipe['substitutions'] != {'J':'v^j','W':'v^k','j':'n+1'}:
        raise ValueError('actual primitive variable/index convention differs')
    V,J,W = [(monomial(*e),ONE[0]) for e in [(1,0,0),(0,1,0),(0,0,1)]]
    def qi(x):
        return rmul(radd(x,neg(inverse(x))),inverse(radd(V,neg(inverse(V)))))
    QJ,QvJ,QW,QvW,Qv2W = [qi(x) for x in [J,rmul(V,J),W,rmul(V,W),rmul(rmul(V,V),W)]]
    QvJW,QJdivW = qi(rmul(rmul(V,J),W)),qi(rmul(J,inverse(W)))
    if not equal(radd(rmul(QvJW,QJdivW),rmul(QW,QvW)),rmul(QJ,QvJ)):
        raise ValueError('generic quantum integer interior identity fails')
    values = {name:decode(rec) for name,rec in recipe['primitive_fractions3'].items()}
    expected_old = neg(rmul(rmul(QW,QvW),inverse(rmul(QJ,QvJ))))
    expected_next = neg(rmul(rmul(QvW,Qv2W),inverse(rmul(QJ,QvJ))))
    expected_ratio = neg(rmul(rmul(QvJW,QJdivW),inverse(rmul(QvW,Qv2W))))
    if not equal(values['old_multiplier'],expected_old) or not equal(values['next_multiplier'],expected_next):
        raise ValueError('original quantum primitive multiplier differs')
    if not equal(values['actual_term_forward_ratio'],expected_ratio):
        raise ValueError('literal term-ratio normalization differs')
    product = rmul(values['next_multiplier'],values['actual_term_forward_ratio'])
    if not equal(product,values['canceled_next_multiplier_times_forward_ratio']):
        raise ValueError('canceled local primitive product differs')
    if not equal(radd(product,neg(values['old_multiplier'])),ONE):
        raise ValueError('generic primitive forward-minus-old is not one')
    polys = {name:polynomial(p) for name,p in recipe['interior_polynomials3'].items()}
    if add(polys['next_cleared_numerator'],polys['negative_old_cleared_numerator']) != polys['common_denominator']:
        raise ValueError('literal cleared quantum sum differs')
    if polys['common_denominator'] != values['old_multiplier'][1]:
        raise ValueError('common denominator is not the original old multiplier denominator')
    if values['old_multiplier'][0] != {e:-c for e,c in polys['negative_old_cleared_numerator'].items()}:
        raise ValueError('literal negative-old sign differs')
    if values['canceled_next_multiplier_times_forward_ratio'] != (polys['next_cleared_numerator'],polys['common_denominator']):
        raise ValueError('canceled product numerator/common differs')
    def endpoint(p,upper):
        result = {}
        for (v,j,k),c in p.items():
            result = add(result,{(v,j+k if upper else j,0):c})
        return result
    old = values['old_multiplier']
    if endpoint(old[0],False) or endpoint(old[0],True) != {e:-c for e,c in endpoint(old[1],True).items()}:
        raise ValueError('true primitive endpoint values differ')
    for i in [0,1]:
        source = recipe['sources'][i]
        path = Path(source['path'])
        if hashlib.sha256(path.read_bytes()).hexdigest() != source['sha256']:
            raise ValueError('immutable source recipe changed')
    source_exact = json.loads(Path(recipe['sources'][0]['path']).read_text())
    norm = recipe['source_normalization']
    if norm['retained_fraction_sign'] != -1 or norm['exact_lambda_fraction2'] != source_exact['pure_lower8_exact_coefficient']:
        raise ValueError('primitive source normalization sign differs from retained original row')
    lam = neg(fraction(norm['exact_lambda_fraction2']))
    v,N = (monomial(1),ONE[0]),(monomial(0,1),ONE[0])
    def qi2(x):
        return rmul(radd(x,neg(inverse(x))),inverse(radd(v,neg(inverse(v)))))
    numerator = rmul(rmul(rmul(v,v),v),N)
    denominator = rmul(radd(v,neg(inverse(v))),
                       rmul(qi2(rmul(rmul(v,v),N)),qi2(rmul(rmul(rmul(v,v),v),rmul(N,N)))))
    if not equal(lam,rmul(numerator,inverse(denominator))):
        raise ValueError('source quantum lambda differs from retained exact self/child coefficient')
    return values,lam


def finite_replay(values,lam):
    v = Fraction(2)
    @lru_cache(None)
    def qi(m):
        return (v**m-v**(-m))/(v-1/v)
    @lru_cache(None)
    def fac(m):
        return Fraction(1) if not m else fac(m-1)*qi(m)
    def t(j,k):
        return (-1)**k*fac(j+k)/(fac(k)*fac(k+1)*fac(j-k))
    def evaluate(f,j,k):
        def p(a):
            return sum((c*v**i*(v**j)**a*(v**k)**b for (i,a,b),c in a.items()),Fraction(0))
        den = p(f[1])
        if not den:
            raise ValueError('actual primitive guard has a pole')
        return p(f[0])/den
    checks = []
    for j in range(1,13):
        G = [evaluate(values['old_multiplier'],j,k)*t(j,k) for k in range(j+1)]
        if G[0] or G[j] != -t(j,j):
            raise ValueError('actual lower or upper primitive endpoint differs')
        for k in range(j):
            if G[k+1]-G[k] != t(j,k):
                raise ValueError('actual finite primitive local difference fails')
            if evaluate(values['actual_term_forward_ratio'],j,k) != t(j,k+1)/t(j,k):
                raise ValueError('actual finite term forward ratio differs')
        closed = (-1)**(j-1)*fac(2*j)/(fac(j)**2*qi(j+1))
        if sum((t(j,k) for k in range(j)),Fraction(0)) != closed:
            raise ValueError('actual finite q-binomial closed sum differs')
        n = j-1
        def channel(a,k):
            return sum(((-1)**(r if a%2 else 0)*v**(a*r*(r+1))*qi(2*r+1)*fac(r+k)/fac(r-k)
                        for r in range(k,n+1)),Fraction(0))
        def top(a,k=0):
            return (-1)**(j if a%2 else 0)*v**(a*j*(j+1))*qi(2*j+1)*fac(j+k)/fac(j-k)
        self5 = sum(((-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))*top(2,k)*channel(-1,k)*v**2/(v**(2*k+2)-1)
                     for k in range(n+1)),Fraction(0))
        U = (-1)**j*fac(2*j)/fac(j)**2
        child = U*top(2)*top(-1)
        gauge = (-1)**n*v**(-n*n-2*n)
        reduced = gauge*v**(2*j*(j+1))*qi(2*j+1)*v/(v-1/v)*closed
        def p(a):
            return sum((c*v**i*(v**n)**b for (i,b,z),c in a.items()),Fraction(0))
        actual_lambda = p(lam[0])/p(lam[1])
        if self5 != reduced or self5 != actual_lambda*child:
            raise ValueError('genuine lower-first self/child normalization fails')
        checks.append(dict(n=n,j=j,local_interior_differences=j,lower_endpoint=0,
                           upper_endpoint='-actual_term(j,j)',actual_closed_sum=True,
                           actual_self5_reduction=True,actual_self5_equals_lambda_true_child=True))
    return checks


def main():
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError('immutable direct q-binomial primitive changed')
    recipe = json.loads(raw)
    values,lam = audit(recipe)
    checks = finite_replay(values,lam)
    mutations = 0
    for name in recipe['primitive_fractions3']:
        changed = copy.deepcopy(recipe)
        unit = changed['primitive_fractions3'][name]['exact_signed_numerator_factor_recipe']
        unit['unit_numerator'] = str(-int(unit['unit_numerator']))
        try:
            audit(changed)
        except ValueError:
            mutations += 1
        else:
            raise ValueError('primitive sign mutation accepted')
    for name in recipe['interior_polynomials3']:
        changed = copy.deepcopy(recipe)
        changed['interior_polynomials3'][name][0][1] = str(1+int(changed['interior_polynomials3'][name][0][1]))
        try:
            audit(changed)
        except ValueError:
            mutations += 1
        else:
            raise ValueError('cleared interior identity mutation accepted')
    changed = copy.deepcopy(recipe)
    changed['source_normalization']['retained_fraction_sign'] = 1
    try:
        audit(changed)
    except ValueError:
        mutations += 1
    else:
        raise ValueError('self/child sign mutation accepted')
    result = dict(schema='actual.lower.first.self.qbinomial.independent.readback.v1',
                  source_sha256=PIN,generic_quantum_polynomial_identity=True,
                  original_multiplier_forward_and_canceled_product_comparisons=4,
                  cleared_polynomial_monomials=[4,4,4],actual_QQ_source_checks=checks,
                  actual_strict_interior_differences=sum(c['local_interior_differences'] for c in checks),
                  true_endpoint_pairs=len(checks),rejected_mutations=mutations,
                  first_initial_n0_included=True,kernel_finite_source_binding_complete=False,
                  independent_source_zero_premise=False,ann_all_proved=False)
    destination = OUT/'actual_lower_first_self_qbinomial_readback.json'
    if destination.exists():
        raise ValueError('preserve completed direct q-binomial independent readback')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':
    main()
