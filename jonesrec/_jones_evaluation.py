"""Exact Jones evaluation in the same coordinates as the atlas."""
from collections import defaultdict
from functools import lru_cache
import json
from itertools import accumulate
from pathlib import Path


@lru_cache(maxsize=1)
def presentations():
    path = Path(__file__).with_name('formula_presentations.json')
    return json.loads(path.read_text())


def _ring():
    from sage.all import PolynomialRing, ZZ
    return PolynomialRing(ZZ, 'q', implementation='FLINT')


def _quotient(numerator, denominator):
    if not denominator:
        raise ZeroDivisionError('The leading coefficient vanishes.')
    quotient, remainder = numerator.quo_rem(denominator)
    if remainder:
        raise ArithmeticError('Expected an exact integer polynomial quotient.')
    return quotient


def _shifted(ring, coefficients):
    if not coefficients:
        return ring.zero(), 0
    shift = min(coefficients)
    return ring({i-shift: c for i,c in coefficients.items()}), shift


def _torus(n, s, t):
    terms = defaultdict(int)
    for j in range(1-n,n,2):
        e = s*t*(j*j+1-n*n)//2
        terms[e-(s+t)*j+1] += 1
        terms[e-(s-t)*j-1] -= 1
    ring = _ring()
    numerator, shift = _shifted(ring, terms)
    result = _quotient(numerator, ring.gen()**(2*n)-1)
    answer = {}
    for i,c in result.dict().items():
        exponent, remainder = divmod(i+shift+n,2)
        if remainder:
            raise ArithmeticError('The torus formula did not descend to q.')
        answer[int(exponent)] = int(c)
    return answer


def _takata(n, spec):
    """Merge prefixes with the same remaining weights and Pochhammer factors."""
    signs, cross = spec['signs'], spec['cross']
    degree = len(signs)
    base, slope = spec['base']
    singles = [[(l+c*n)*v+s*v*(v-1)//2 for v in range(n)]
               for l,c,s in zip(spec['linear'],spec['color'],spec['squared'])]
    groups = {}
    ring = _ring()
    q = ring.gen()
    factorials = [ring.one()]
    for k in range(1,n):
        factorials.append(factorials[-1]*(1-q**k))

    def advance(states, i):
        next_states = {}
        row = cross[i][i+1:]
        changes_weights = any(row)
        size = 0
        for (parts, used, effects), weights in states.items():
            budget = n-1-used
            tail = effects[1:]
            for v in range(budget+1):
                shape = tuple(sorted((*parts,v))) if v else parts
                shift = singles[i][v]+effects[0]*v
                sign = -1 if signs[i]==1 and v%2 else 1
                final = v==budget or i==degree-1
                if final:
                    output = groups.setdefault(shape,{})
                else:
                    future = tuple(x+v*y for x,y in zip(tail,row)) if v and changes_weights else tail
                    output = next_states.setdefault((shape,used+v,future),{})
                old_size = len(output)
                for exponent, coefficient in weights.items():
                    exponent += shift
                    value = output.get(exponent,0)+sign*coefficient
                    if value:
                        output[exponent] = value
                    else:
                        output.pop(exponent,None)
                if not final:
                    size += len(output)-old_size
                    if len(next_states)>=32000 or size>=320000:
                        advance(next_states,i+1)
                        next_states.clear()
                        size = 0
        if next_states:
            advance(next_states,i+1)

    advance({((),0,(0,)*degree):{base+slope*n:1}},0)
    result = defaultdict(int)
    for shape, weights in groups.items():
        if not weights:
            continue
        used = sum(shape)
        denominator = factorials[n-1-used]
        for part in shape:
            denominator *= factorials[part]
        factor = _quotient(factorials[n-1]*factorials[used],denominator)
        weight, shift = _shifted(ring,weights)
        for i,c in (weight*factor).dict().items():
            result[int((i+shift)*spec['mirror'])] += int(c)
    return {i:c for i,c in result.items() if c}


def closed_form(color, spec):
    if spec['method']=='torus':
        return _torus(color,spec['s'],spec['t'])
    return _takata(color,spec)


def recurrence_step(index, groups, seeds, *, index_origin=1):
    """Extend a stored recurrence, with Jones origin 1 and Habiro origin 0."""
    ring = _ring()
    order = len(groups)-1
    first = index-order
    def at(group):
        coefficients = defaultdict(int)
        for j,e,c in group:
            coefficients[e+j*(first-index_origin)] += c
        return _shifted(ring,{i:c for i,c in coefficients.items() if c})

    products = []
    for group, seed in zip(groups,seeds):
        a, e = at(group)
        b, f = _shifted(ring,seed)
        if a and b:
            products.append((a*b,e+f))
    divisor, offset = at(groups[-1])
    shift = min((e for _,e in products), default=0)
    numerator = -sum((p.shift(e-shift) for p,e in products),ring.zero())
    result = _quotient(numerator,divisor)
    return {int(e+shift-offset):int(c) for e,c in result.dict().items()}


def recurrence_groups(record):
    groups = [[] for _ in range(record['order']+1)]
    for b,j,e,c in record['coefficients']:
        groups[b].append((j,e,int(c)))
    return groups


def bridge_data(l,t):
    d = (l-1)//2
    signs = [(-1)**(((2*j-1)*t)//l) for j in range(1,d+1)]
    ranks = [(abs(((2*j-1)*t+l)%(2*l)-l)+1)//2 for j in range(1,d+1)]
    indices = [ranks.index(k)+1 for k in range(1,d+1)]
    return d, signs, ranks, indices


def takata_weights(l,t,n):
    d, signs, ranks, indices = bridge_data(l,t)
    ds = (l-t)//2
    sign = lambda j: signs[j-1]
    # This integer is the exponent of q in a summand after the Pochhammer
    # prefactor is separated. It is quadratic in the successive differences.
    def exponent(changes):
        u = (0,*accumulate(changes))
        A = -sum(sum(sign(indices[k-1])+sign(indices[d-k]) for k in range(ranks[j-1],d+1)) *
                 changes[j-1] for j in range(1,d+1))
        A -= sum((sign(j+1)+sign(d+1-j))*u[j] for j in range(1,d))
        A -= (sign(d)+1)*u[d]+2*sum(signs)
        assert A % 2 == 0
        A //= 2
        B = sum((1-sign(i))*u[i-1]//2 for i in indices[:ds])
        B += sum(-u[i-1]+(1+sign(i))*u[i]//2 for i in indices[ds:])
        B -= (1+sign(d))*u[d]
        B += sum((sign(j+1)-sign(j))*u[j]//2 for j in range(1,d))
        B -= sum((sign(i)-sign(h))*changes[i-1]*changes[h-1]//2
                 for k,i in enumerate(indices) for h in indices[k+1:] if h<i)
        B += sum(sign(j)*sum(changes[i-1] for i in indices[:ranks[j-1]])*u[j-1]
                 for j in range(1,d+1))
        if l<2*t:
            B += sum((1+sign(i))*u[i-1]//2 for i in indices[ds:(t-1)//2])
        else:
            B -= sum((1+sign(i))*u[i-1]//2 for i in indices[(t+1)//2:ds])
        return A*(n-1)+B-(n*u[d] if sign(d)==-1 else 0) + sum(
            m*(m+1)//2 for m,s in zip(changes,signs) if s==1)
    return signs, exponent


@lru_cache(maxsize=None)
def takata_parameters(l,t,mirror):
    import numpy as np
    signs, at_zero = takata_weights(l,t,0)
    _, at_one = takata_weights(l,t,1)
    d = len(signs)
    zero = (0,)*d
    base = at_zero(zero)
    slope = at_one(zero)-base
    units = [tuple(int(i==j) for j in range(d)) for i in range(d)]
    linear = [at_zero(v)-base for v in units]
    color = [at_one(v)-at_zero(v)-slope for v in units]
    squared = [at_zero(tuple(2*x for x in v))-base-2*c for v,c in zip(units,linear)]
    cross = [tuple(at_zero(tuple(x+y for x,y in zip(units[i],units[j])))-base-linear[i]-linear[j]
                   if j>i else 0 for j in range(d)) for i in range(d)]
    for i in range(d):
        for j in range(i+1,d):
            assert at_one(tuple(x+y for x,y in zip(units[i],units[j]))) == (
                base+slope+linear[i]+linear[j]+color[i]+color[j]+cross[i][j])
    # A small rank across the assigned/unassigned cut limits the number of
    # different future linear weights the browser has to retain.
    matrix = np.array(cross)
    matrix = matrix+matrix.T
    def score(prefix, suffix):
        cut = matrix[np.ix_(prefix,suffix)]
        if not cut.size:
            return 0,0
        return int(np.linalg.matrix_rank(cut)),len({tuple(row) for row in cut if any(row)})

    def greedy(first):
        order = [first]
        remaining = [i for i in range(d) if i != first]
        while remaining:
            index = min(remaining, key=lambda i: (score([*order,i],
                        [j for j in remaining if j != i]),i))
            order.append(index)
            remaining.remove(index)
        return order

    def cost(order):
        cuts = [score(order[:i],order[i:]) for i in range(1,d)]
        return sum(10**rank for rank,_ in cuts),sum(unique for _,unique in cuts)

    order = min([list(range(d)),*(greedy(i) for i in range(d))],key=cost)
    def arranged(values):
        return [values[i] for i in order]

    return dict(method='takata', mirror=mirror, base=[base,slope], signs=arranged(signs),
                linear=arranged(linear), color=arranged(color), squared=arranged(squared),
                cross=[[int(matrix[i,j]) for j in order] for i in order])


@lru_cache(maxsize=1)
def habiro_values():
    return json.loads(Path(__file__).with_name('habiro_values.json').read_text())


def habiro_value(jones, previous):
    """One step of cyclotomic inversion, reusing the preceding coefficients."""
    q = jones.parent().gen()
    n = len(previous)+1
    point = q**n+q**(-n)
    product = jones.parent().one()
    numerator = jones
    for k, coefficient in enumerate(previous, 1):
        numerator -= coefficient*product
        product *= point-q**k-q**(-k)
    ring = _ring()
    a, i = _shifted(ring, numerator.dict())
    b, j = _shifted(ring, product.dict())
    return {int(e+i-j): int(c) for e,c in _quotient(a,b).dict().items()}


def formula_for(descriptor, second=None):
    """Select a closed sum in the presentation's Jones convention."""
    from math import gcd
    import re
    if descriptor['type']=='two_bridge':
        p, m = descriptor['presentation']
        return takata_parameters(p, m if m%2 else p-m, 1), -1 if m%2 else 1
    if descriptor['type']=='braid' and descriptor['strands']<=2:
        twist = sum(1 if crossing>0 else -1 for crossing in descriptor['word'])
        return dict(method='torus', s=-2, t=twist or 1), 1
    if descriptor['type']!='name':
        return None
    spec = presentations().get(descriptor['name'])
    if spec is None:
        name = descriptor['specification']
        match = re.fullmatch(r'T\(\s*(\d+)\s*,\s*(\d+)\s*\)', name)
        if match:
            s, t = map(int, match.groups())
            if min(s,t)>0 and gcd(s,t)==1:
                spec = dict(method='torus', s=-s, t=t)
        elif match := re.fullmatch(r'b\(\s*(\d+)\s*,\s*(\d+)\s*\)|(\d+)/(\d+)', name):
            p, m = map(int, filter(None,match.groups()))
            if p%2 and 0<m<p and gcd(p,m)==1:
                return takata_parameters(p, m if m%2 else p-m, 1), -1 if m%2 else 1
    if spec is None:
        return None
    if second is not None:
        actual = closed_form(2, spec)
        if actual != second.dict():
            if {-i:c for i,c in actual.items()} == second.dict():
                return spec, -1
            return None
    return spec, 1
