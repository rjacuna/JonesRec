"""Isolated deterministic finite-parameter experiment, not a production backend.

Run from the repository root:
  PYTHONPATH=twobridge:out/u_research/symbolic_moment_crt sage -python \
    research/annihilator_shortcuts_20261013/finite_parameter_pilot.py

The imported context manager replaces and restores caches and coefficient
parents. No source files, production stores, or worker checkpoints are changed.
"""
import contextlib
import argparse
import hashlib
import json
import time
from pathlib import Path

from sage.all import GF, PolynomialRing, binomial, previous_prime
import prototype as C
import u_moment_engine as M
import u_support as S
import u_optimized_pipeline as P
import u_laurent_engine as L
import relative_fusion as F
from le_geometry import as_curve
from k811_longitude_first_jet import basis
from u_laurent_crt import coefficient_bound

OUT = Path(__file__).resolve().parent


@contextlib.contextmanager
def numeric_field(prime, alpha):
    with C.field(prime):
        field = GF(prime)
        M.KL.R, M.KL.A = field, field(alpha)
        F.R, F.A = field, field(alpha)
        F.P = PolynomialRing(field, names=('x', 'xp', 'y'))
        F.xx, F.xp, F.yy = F.P.gens()
        F.delta = -F.A**2-F.A**-2
        yield field


def bounds_for(spec):
    crossings = len(spec['order'])
    trivial = sum(tuple(w) == (0, 0) for w in spec['loops'])
    exponents = [int(row[0]) for row in spec['factor']]
    return {'crossings': crossings, 'initial_trivial_loops': trivial,
            'lower': min(exponents)-5*crossings-2*trivial,
            'upper': max(exponents)+5*crossings+2*trivial,
            'parities': sorted({(e+crossings) % 2 for e in exponents}),
            'height': coefficient_bound(spec)}


def run(knot):
    # Hard local benchmark allowlist; see MISTAKES.md section 9.
    parameters = {'3_1': (3, 1), '4_1': (5, 3), '5_2': (7, 5)}
    p, b = parameters[knot]
    maximum = (p-1)//2
    started = time.perf_counter()
    points = P.curve_for(p, b, 'U')
    diagram, _ = M.compile_curve(points)
    witness = S.support_witness(as_curve(points), search=True)
    support = S.bounds(witness, maximum)
    nodes = S.nodes(support)
    power_bounds = []
    for j in range(maximum+1):
        spec, _ = L.compile_diagram([as_curve(points)]+basis(j), r3=200, beam=50)
        power_bounds.append(bounds_for(spec))
    # This pilot uses a common interval/parity for all requested colors.
    lower = min(b['lower'] for b in power_bounds)
    upper = max(b['upper'] for b in power_bounds)
    parities = {p for b in power_bounds for p in b['parities']}
    stride = 2 if len(parities) == 1 else 1
    if stride == 2:
        parity = next(iter(parities))
        lower += (parity-lower) % 2
        upper -= (upper-parity) % 2
    degree = (upper-lower)//stride
    heights = [sum(int(binomial(j-k, k))*power_bounds[j-2*k]['height']
                   for k in range(j//2+1)) for j in range(maximum+1)]
    preparation = time.perf_counter()-started
    print(json.dumps({'knot': knot, 'maximum_color': maximum,
                      'coordinate_nodes': len(nodes), 'parameter_nodes_per_prime': degree+1,
                      'max_height_bits': max(heights).bit_length()}), flush=True)
    parent = M.KL.R
    try:
        with numeric_field(536870909, 1):
            M.evaluate(diagram, 1, 0, method='bilinear', max_states=20000)
    except ZeroDivisionError:
        pole_rejected = True
    else:
        raise AssertionError('A=1 must be rejected by this rational recoupling implementation')
    assert M.KL.R is parent

    residues = [{} for _ in heights]
    modulus, prime = 1, 536870909
    records = []
    while modulus <= 2*max(heights):
        prime_start = time.perf_counter()
        samples = []
        used_nodes = set()
        failures = []
        contraction = 0.0
        coordinate_interpolation = 0.0
        alpha = 2
        while len(samples) < degree+1:
            xnode = pow(alpha, stride, prime)
            if xnode in used_nodes:
                alpha += 1
                continue
            try:
                with numeric_field(prime, alpha):
                    values = [{} for _ in heights]
                    for a, b in nodes:
                        t0 = time.perf_counter()
                        moments, stats = M.evaluate(diagram, a, b, method='bilinear', max_states=20000)
                        contraction += time.perf_counter()-t0
                        for j, scalar in enumerate(M.colors(moments, maximum)):
                            values[j][a, b] = scalar
                    t0 = time.perf_counter()
                    polynomials = [S.interpolate(v, support) for v in values]
                    encoded = [{tuple(map(int, ij)): int(c) for ij, c in f.dict().items()}
                               for f in polynomials]
                    coordinate_interpolation += time.perf_counter()-t0
            except ZeroDivisionError as exc:
                failures.append({'alpha': alpha, 'type': type(exc).__name__})
                alpha += 1
                continue
            except ValueError as exc:
                if 'singular' not in str(exc):
                    raise
                failures.append({'alpha': alpha, 'type': str(exc)})
                alpha += 1
                continue
            samples.append((alpha, encoded))
            used_nodes.add(xnode)
            alpha += 1
        assert M.KL.R is parent
        t0 = time.perf_counter()
        field = GF(prime)
        ring = PolynomialRing(field, 'z')
        recovered = []
        # Include the entire proved X,y support, including identically zero
        # coefficients. This is not interpolation on a guessed sparse support.
        monomials = [(i, j) for i in range(support['X']+1)
                     for j in range(support['y']+1) if i+j <= support['total']]
        for j in range(maximum+1):
            result = {}
            for ij in monomials:
                polynomial = ring.lagrange_polynomial([
                    (field(a)**stride, field(data[j].get(ij, 0))*field(a)**(-lower))
                    for a, data in samples])
                assert polynomial.degree() <= degree
                for e, c in polynomial.dict().items():
                    result[(*ij, lower+stride*int(e))] = int(c)
            recovered.append(result)
        parameter_interpolation = time.perf_counter()-t0
        inverse = pow(modulus % prime, -1, prime)
        residues = [{key: r.get(key, 0)+modulus*((v.get(key, 0)-r.get(key, 0))*inverse % prime)
                     for key in r.keys() | v.keys()} for r, v in zip(residues, recovered)]
        modulus *= prime
        records.append({'prime': prime, 'parameter_nodes': [a for a, _ in samples],
                        'failed_nodes': failures, 'contractions': len(samples)*len(nodes),
                        'contraction_seconds': contraction,
                        'coordinate_interpolation_seconds': coordinate_interpolation,
                        'parameter_interpolation_seconds': parameter_interpolation,
                        'total_seconds': time.perf_counter()-prime_start})
        print(json.dumps({'prime': prime, 'completed_parameter_nodes': len(samples),
                          'seconds': records[-1]['total_seconds']}), flush=True)
        prime = int(previous_prime(prime))
    centered = [{key: (v if v <= modulus//2 else v-modulus) for key, v in r.items()}
                for r in residues]
    for r, h in zip(centered, heights):
        assert all(abs(v) <= h for v in r.values())
    coordinates = [F.P(sum(c*F.A**e*F.xx**(2*i)*F.yy**j for (i, j, e), c in r.items()))
                   for r in centered]
    deterministic_seconds = time.perf_counter()-started
    t0 = time.perf_counter()
    reference, _ = P.laurent_columns(points, maximum, r3=200, beam=50)
    reference_seconds = time.perf_counter()-t0
    assert coordinates == [f(xp=F.xx) for f in reference]
    sources = C.manifest()
    for mod in (S, P, L, __import__('u_laurent_crt')):
        path = Path(mod.__file__).resolve()
        sources[str(path)] = hashlib.sha256(path.read_bytes()).hexdigest()
    sources[str(Path(__file__).resolve())] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    receipt = {'knot': knot, 'maximum_color': maximum,
               'status': 'deterministic reconstruction; exact independent Laurent agreement',
               'not_a_large_knot_annihilation_certificate': True,
               'field': 'GF(p), A specialized before contraction', 'symbolic_A': False,
               'support_witness': witness, 'coordinate_bound': support,
               'coordinate_nodes': nodes, 'power_bounds': power_bounds,
               'lower_A_exponent': lower, 'upper_A_exponent': upper,
               'exponent_stride': stride, 'interpolation_degree': degree,
               'integer_heights': list(map(str, heights)), 'modulus': str(modulus),
               'pole_rejected': pole_rejected, 'coefficient_parent_restored': M.KL.R is parent,
               'preparation_seconds': preparation, 'fibers': records,
               'deterministic_seconds': deterministic_seconds,
               'laurent_reference_seconds': reference_seconds,
               'polynomials': list(map(str, coordinates)), 'sources': sources,
               'proof_premise': 'existing relative-moment identity and cut bounds; integral uncolored smoothing support and height bounds'}
    (OUT/('finite_parameter_receipt_'+knot+'.json')).write_text(json.dumps(receipt, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'knot': knot, 'completed': True, 'seconds': deterministic_seconds,
                      'laurent_seconds': reference_seconds, 'matches': True}), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knot', choices=('3_1', '4_1', '5_2'))
    run(parser.parse_args().knot)
