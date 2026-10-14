"""Exact fail-fast tests for lifting SkeinA's group longitude to ribbon words.

This tests a specific cheap candidate, not a complete Korinman--Murakami
implementation. The local twist test checks why ordinary closure is wrong.
The knot test independently evaluates the geometric trefoil U vacuum column.
"""
import json
from pathlib import Path
import sys
import time
from sage.all import QQ, PolynomialRing, matrix, identity_matrix, vector

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'twobridge'))
from le_geometry import peripheral, as_curve
from k811_longitude_first_jet import product_jet
from u_laurent_engine import compile_diagram, evaluate, to_legacy
from skein_store import digest


def free_reduce(word):
    result = []
    for letter in word:
        if result and result[-1] == -letter:
            result.pop()
        else:
            result.append(letter)
    return result


def inverse(word):
    return [-a for a in word[::-1]]


def skeina_trefoil_word():
    """Direct transcription of Tangle.Plat on the plat sigma_2^3.

    Retains the walk before applying toTangleGroup and free reduction.
    """
    braid = [2, 2, 2]
    loops = [[[i] for i in range(1, 5)]]
    for letter in braid:
        k = abs(letter) - 1
        ws = [w[:] for w in loops[-1]]
        a, b = ws[k:k+2]
        ws[k:k+2] = [free_reduce(a+b+inverse(a)), a] if letter > 0 else [b, free_reduce(inverse(b)+a+b)]
        loops.append(ws)
    caps = {1: 2, 2: 1, 3: 4, 4: 3}
    pos, height, direction = 1, 0, 1
    longitude, dirs, events = [], {1: 1}, []
    while True:
        if direction == 1 and height == len(braid):
            pos, direction = caps[pos], -1
            continue
        if direction == -1 and height == 0:
            dirs[pos] = -1
            pos = caps[pos]
            if pos == 1:
                break
            direction, dirs[pos] = 1, 1
            continue
        index = height if direction == 1 else height - 1
        letter = braid[index]
        k, sign = abs(letter), 1 if letter > 0 else -1
        over_top = k if sign > 0 else k + 1
        over_bottom = k + 1 if sign > 0 else k
        over = over_top if direction == 1 else over_bottom
        if pos in (k, k+1) and pos != over:
            word = loops[index][over_top - 1]
            word = word if -sign * direction > 0 else inverse(word)
            events.append({'crossing': index, 'direction': direction,
                           'over_meridian_word': word})
            longitude += word
        pos = k + 1 if pos == k else k if pos == k+1 else pos
        height += direction
    exponent = sum((1 if a > 0 else -1) * dirs[abs(a)] for a in longitude)
    correction = [-1 if exponent > 0 else 1] * abs(exponent)
    longitude += correction
    top_caps = {1: [1], 2: [-1], 3: [2], 4: [-2]}
    substituted = []
    for a in longitude:
        w = top_caps[abs(a)]
        substituted += w if a > 0 else inverse(w)
    return free_reduce(substituted), events, exponent


def run():
    S = PolynomialRing(QQ, names=('t', 'x1', 'x2', 'y'))
    F = S.fraction_field()
    t, x1, x2, y = map(F, S.gens())
    I = identity_matrix(F, 4)
    A1 = matrix(F, [[0, 1, 0, 0], [-t**-4, -t**-2*x1, 0, 0],
        [-t**-4*x1*x2-t**-6*y, -t**-2*x2, -t**-2*x1, -t**-4],
        [t**-2*x2, -t**-2*y, 1, 0]])
    A2 = matrix(F, [[0, 0, 1, 0], [0, 0, 0, 1],
        [-t**-4, 0, -t**-2*x2, 0], [0, -t**-4, 0, -t**-2*x2]])
    generators = {1: A1, 2: A2}
    for index, x in ((1, x1), (2, x2)):
        A = generators[index]
        assert A*A+t**-2*x*A+t**-4*I == 0
        generators[-index] = -t**4*A-t**2*x*I
        assert A*generators[-index] == I == generators[-index]*A

    # In the V1* tensor V1 coefficient block, B contains V0 plus V2.
    # Balancing gives theta_B=A^6 R^2=P0+A^8 P2.
    delta = -t**2-t**-2
    e = matrix(F, [[0,0,0,0], [0,-t**2,1,0],
                    [0,1,-t**-2,0], [0,0,0,0]])
    assert e*e == delta*e
    P0, P2 = e/delta, I-e/delta
    crossing = t*I+t**-1*e
    theta_B = t**6*crossing*crossing
    assert theta_B == P0+t**8*P2
    assert (theta_B-I).rank() == 3
    assert (theta_B-I)*P0 == 0

    start = time.perf_counter()
    word, events, correction = skeina_trefoil_word()
    state = vector(F, [1, 0, 0, 0])
    for letter in word:
        state = state*generators[letter]
    candidate = state.dot_product(vector(F, [delta, x1, x2, y]))
    word_seconds = time.perf_counter()-start

    start = time.perf_counter()
    points = peripheral(3, 1, 0)[0]
    spec, unused = compile_diagram([as_curve(points)], store=None, r3=200, beam=50)
    coefficients, stats = evaluate(spec)
    from relative_fusion import xx, xp, yy, A
    geometric = to_legacy(coefficients)
    # An exact failure after filling both holes refutes equality of U columns.
    candidate_filled = candidate.subs({x1: delta, x2: delta, y: delta})
    geometric_raw_filled = F(str(geometric(x=-(A**2+A**-2),
                                      xp=-(A**2+A**-2),
                                      y=-(A**2+A**-2))).replace('A', 't'))
    writhe = product_jet(points, 0)[1](x=-2, y=-2)/6
    assert writhe == int(writhe)
    geometric_filled = geometric_raw_filled*(-t**3)**(-int(writhe))
    geometric_seconds = time.perf_counter()-start
    residual = candidate_filled-geometric_filled
    result = {
        'schema': 'categorical-cheap-word-gate-v2-framed',
        'sources': {
            'word_matrices': 'https://arxiv.org/html/2402.06891v2#S5.SS2',
            'twisted_closure': 'https://arxiv.org/html/2211.04252v1#S8',
            'skeina_walk': '/Users/drakezhard/Projects/SkeinA/src/Tangle/Plat.hs'},
        'knot': '3_1', 'longitude_word': word, 'walk_events': events,
        'meridian_exponent_correction': correction,
        'local_inverse_and_quadratic_checks': True,
        'degree_one_coefficient_block_dimension': 4,
        'ordinary_unit_slice_relation_rank': 0,
        'twisted_unit_slice_relation_rank': int((theta_B-I).rank()),
        'twist_scalar_on_adjoint': str(t**8),
        'candidate_word_seconds': word_seconds,
        'geometric_column_seconds': geometric_seconds,
        'candidate_filled': str(candidate_filled),
        'geometric_raw_filled': str(geometric_raw_filled),
        'geometric_U_writhe': int(writhe),
        'geometric_surface_framing_factor': str((-t**3)**(-int(writhe))),
        'geometric_filled': str(geometric_filled),
        'exact_residual': str(residual),
        'residual_nonzero': bool(residual),
        'geometric_stats': stats,
        'candidate_is_complete_KM_route': False,
        'decision': ('reject naive group-word lift at trefoil; do not escalate'
                     if residual else 'filled test inconclusive; no full action equivalence'),
        'scope': 'exact necessary-condition failure, not disproof of categorical method',
    }
    path = Path(__file__).with_name('categorical_gate_framed.json')
    if path.exists():
        raise FileExistsError(path)
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result), flush=True)


if __name__ == '__main__':
    run()
