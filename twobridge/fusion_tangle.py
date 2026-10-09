"""Exact relative TL contraction, local fusion rules, and annular colored cores.

The trefoil prototype lowers the two-channel fusion projectors to a shared
connectivity frontier. It retains x,x',y loops; it is not a scalar Jones closure.
General high-color bundle-to-bundle F-move compression is NOT implemented here.
"""
import sys
from functools import lru_cache
from pathlib import Path
from sage.all import QQ, PolynomialRing, matrix
import graph_bracket as G
from skein_store import digest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'skein'))
import recoupling as KL

RULE_VERSION = 'relative-tl-fusion-v2'


def chebyshev(n):
    """S_n in the annular JW basis, as integer power-basis coefficients."""
    if n < 0:
        raise ValueError('negative color')
    a, b = [1], [0, 1]
    for _ in range(n):
        c = [0] + b
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    return a


def annular_basis_matrix(rank, ring=QQ):
    """Columns express S_j(y) in 1,y,...; invertible without t-denominators."""
    if rank < 1:
        raise ValueError('positive rank required')
    columns = [chebyshev(j) for j in range(rank)]
    return matrix(ring, rank, rank,
                  lambda i, j: columns[j][i] if i < len(columns[j]) else 0)


@lru_cache(None)
def fusion_rules():
    """Derive the elementary braiding from KL channels 0 and 2."""
    A = KL.A
    delta = KL.Delta(1)
    l0, l2 = KL.twist(1, 1, 0), KL.twist(1, 1, 2)
    # P0=e/delta, P2=I-e/delta, hence R=lambda0*P0+lambda2*P2.
    cupcap, identity = (l0-l2)/delta, l2
    assert cupcap == 1/A and identity == A
    F = matrix(KL.R, [[KL.recouple(1, 1, i, 1, 1, j) for j in (0, 2)] for i in (0, 2)])
    assert F*F == matrix.identity(KL.R, 2)
    # Recoupled braiding is genuinely the F-diagonal-F operator.
    B = F*matrix.diagonal(KL.R, [l0, l2])*F
    assert B*F == F*matrix.diagonal(KL.R, [l0, l2])
    return {'cupcap_exponent': -1, 'identity_exponent': 1,
            'channels': [0, 2], 'F': [[str(c) for c in row] for row in F.rows()]}


def compile_curves(curves):
    edges, loops = G.from_curves(curves)
    original = len(edges)//4
    edges, factor, removed = G.simplify(edges)
    graph_key = G.canonical(edges)
    edges = G.decode(graph_key)
    order = G.crossing_order(edges)
    # Positive majorant contraction: no cancellation, intervals for t support,
    # and l1 norms for coefficients. This proves bounds without evaluating the
    # coefficient polynomials or assuming a reconstructed support is complete.
    c = len(order)
    states = {(): (0, 0, 1)}
    done = set()
    for v in order:
        new = {}
        for key, (lo, hi, mass) in states.items():
            for exponent, pair in [(-1, [(0, 1), (2, 3)]), (1, [(0, 3), (1, 2)])]:
                kk, ll = G.step_match(key, v, pair, edges, done)
                trivial = sum(w == (0, 0) for w in ll)
                value = (lo+exponent-2*trivial, hi+exponent+2*trivial, mass*2**trivial)
                if kk in new:
                    old = new[kk]
                    value = (min(old[0], value[0]), max(old[1], value[1]), old[2]+value[2])
                new[kk] = value
        states = new
        done.add(v)
    lo, hi, mass = states[()]
    fexps = [m[0] for m in factor.d]
    initial_trivial = sum(w == (0, 0) for w in loops)
    lo += min(fexps)-2*initial_trivial
    hi += max(fexps)+2*initial_trivial
    mass *= sum(abs(v) for v in factor.d.values())*2**initial_trivial
    spec = {'schema': RULE_VERSION, 'edges': [list(e) for e in graph_key],
            'loops': [list(w) for w in loops], 'order': order,
            'factor': [[*m, int(v)] for m, v in sorted(factor.d.items())],
            't_band': [lo, hi], 'integer_coefficient_bound': str(mass),
            'original_crossings': original, 'contracted_crossings': c,
            'removed_R1_R2': removed}
    return spec


def encode_poly(p):
    return [[*map(int, m), int(c)] for m, c in sorted(p.dict().items())]


def decode_poly(record, ring):
    return ring({tuple(row[:-1]): ring.base_ring()(row[-1]) for row in record})


def contract(spec, field, tvalue, store=None, checkpoint_every=5, stop_after=None):
    """Evaluate at tvalue, keeping x,x',y symbolic. Resume a complete frontier.

    A checkpoint records the WHOLE frontier after an explicitly numbered layer;
    writing its content and manifest is one database transaction in Store.put.
    """
    rules = fusion_rules()
    tvalue = field(tvalue)
    if not tvalue:
        raise ValueError('t must be invertible')
    if not tvalue**4+1:
        raise ValueError('elementary fusion projector has zero denominator')
    ring = PolynomialRing(field, names=('x', 'xp', 'y'))
    x, xp, y = ring.gens()
    delta = -tvalue**2-tvalue**-2
    mon = {(0, 0): ring(delta), (1, 0): x, (0, 1): xp, (1, 1): y}
    task_spec = {'diagram': digest(spec), 'rule': RULE_VERSION,
                 'prime': int(field.characteristic()), 't': int(tvalue)}
    task = digest(task_spec)
    if store:
        store.put(task, 'input', 0, task_spec)
        old = store.get(task, 'result', 0)
        if old is not None:
            return decode_poly(old, ring), task, True
    edges = G.decode(tuple(tuple(e) for e in spec['edges']))
    order = spec['order']
    states, start = {(): ring.one()}, 0
    if store:
        slots = store.slots(task, 'frontier')
        if slots:
            start = max(map(int, slots))
            snapshot = store.get(task, 'frontier', start)
            if snapshot['layer'] != start or start > len(order):
                raise ValueError('bad checkpoint layer')
            states = {tuple(tuple(e) for e in k): decode_poly(p, ring)
                      for k, p in snapshot['states']}
    done = set(order[:start])
    performed = 0
    for idx in range(start, len(order)):
        v = order[idx]
        new = {}
        for key, poly in states.items():
            for exponent, pair in [(rules['cupcap_exponent'], [(0, 1), (2, 3)]),
                                   (rules['identity_exponent'], [(0, 3), (1, 2)])]:
                kk, loops = G.step_match(key, v, pair, edges, done)
                fac = ring(tvalue**exponent)
                for u, w in loops:
                    fac *= mon[abs(u), abs(w)]
                new[kk] = new.get(kk, ring.zero()) + poly*fac
        states = {k: p for k, p in new.items() if p}
        done.add(v)
        performed += 1
        stopping = stop_after is not None and performed >= stop_after
        if store and ((idx+1) % checkpoint_every == 0 or idx+1 == len(order) or stopping):
            store.put(task, 'frontier', idx+1,
                      {'layer': idx+1, 'states': [[k, encode_poly(p)] for k, p in sorted(states.items())]})
        if stopping:
            raise InterruptedError('intentional interruption after durable frontier')
    if not states:
        result = ring.zero()
    else:
        if set(states) != {()}:
            raise ValueError('unclosed relative tangle')
        result = states[()]
    factor = ring.zero()
    for e, a, b, c, coefficient in spec['factor']:
        factor += field(coefficient)*tvalue**e*x**a*xp**b*y**c
    for u, w in spec['loops']:
        factor *= mon[abs(u), abs(w)]
    result *= factor
    if store:
        store.put(task, 'result', 0, encode_poly(result))
    return result, task, False
