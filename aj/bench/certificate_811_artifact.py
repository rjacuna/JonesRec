"""Portable exact certificate/provenance data for the 8_11 local stages.

No serialization field implies a boundary or fixed-Ahat theorem. Those
obligations are recorded explicitly even when local algebra replays exactly.
"""
import argparse
import hashlib
import json
import sys
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'aj'))
from sage.all import load
from rational_identity import flatten_terms
from knot_sum import serialize
from multitelescoping import from_knot_term
from certificate_811_local import OUT, STAGES, setup


def polynomial(p):
    return [[list(map(int, es)) if hasattr(es, '__iter__') else [int(es)],
             int(c.numerator()), int(c.denominator())] for es, c in p.dict().items()]


def rational(f):
    return dict(numerator=polynomial(f.numerator()), denominator=polynomial(f.denominator()),
                denominator_factorization=[dict(polynomial=polynomial(p), multiplicity=int(e))
                                            for p, e in f.denominator().factor()],
                denominator_unit=str(f.denominator().factor().unit()))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--stage', choices=list(STAGES), default='z6')
    a = ap.parse_args()
    start = time.perf_counter()
    source, term, active = setup(a.stage)
    original = from_knot_term(term, STAGES[a.stage], [a.stage])
    active_cert = load(str(OUT/f'{a.stage}_active.sobj'))
    original_cert = load(str(OUT/f'{a.stage}_original.sobj'))
    for p, result in [(active, active_cert), (original, original_cert)]:
        if not p.verify(result['coefficients'], result['certificates']):
            raise ArithmeticError('certificate replay failed before serialization')
    payload = dict(format='jonesrec_local_rational_certificate_v1', knot='8_11',
                   source=serialize(source), local_outer_shift=STAGES[a.stage],
                   eliminated_binder=a.stage, unit_lattice_scales=term.scales,
                   integral_polynomial_indices=list(map(str, term.integrality)),
                   fixed_Ahat_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                   source_identification_in_Lean_proved=False,
                   local_interior_exactly_verified=True, fixed_Ahat_certified=False,
                   lower_endpoint_identity=None, upper_endpoint_identity=None,
                   boundary_obligations=['Regularize reciprocal-factorial support creation at shifted lower limits.',
                                         'Prove flux endpoints with every source support guard.',
                                         'Account for outer-channel shift range changes.'],
                   global_obligations=['Eliminate remaining binders while retaining flux provenance.',
                                       'Reduce the stored fixed Ahat to source identities.',
                                       'Prove the resulting complete finite-sum identity in Lean.'])
    for label, p, result in [('active', active, active_cert), ('original', original, original_cert)]:
        coeffs = [p.L(x) for x in result['coefficients']]
        terms = flatten_terms(coeffs+result['certificates'])
        payload[label] = dict(variables=list(terms[0].parent().ring().variable_names()),
                              coefficients=[rational(x) for x in terms[:len(coeffs)]],
                              fluxes=[rational(x) for x in terms[len(coeffs):]],
                              identity_convention='sum_i a_i t(e+i,z)/t(e+r,z) '
                                                  '= rho_z(e+r,z) B(e,z+1)-B(e,z)',
                              reference_order=len(coeffs)-1,
                              original_source_gauge_restored=label == 'original')
    path = OUT/f'{a.stage}_portable_certificate.json'
    path.write_text(json.dumps(payload, separators=(',', ':'))+'\n')
    print(json.dumps(dict(stage=a.stage, portable_bytes=path.stat().st_size,
                          sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          exact_replays=2, seconds=time.perf_counter()-start,
                          boundaries_certified=False, fixed_Ahat_certified=False)), flush=True)


if __name__ == '__main__':
    main()
