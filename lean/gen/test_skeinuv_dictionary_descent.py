"""Source-pinned exact tests of complete Laurent/Weyl dictionary descent.

The oracle substitutes the output characters directly into the original
rational-function field; it does not regroup exponents or reuse chebyshev.
"""
import hashlib
import json
import random
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'twobridge/symbolic_fusion_runtime'))
from generic import A, u, v, F
from descent import descend, chebyshev

z, w = A**2*u**2, A**2*v**4
x, y = -(z+1/z), -(w+1/w)


def orbit(n, q):
    return F(1) if n == 0 else q**n + q**(-n)


def realize(output):
    assert all(bp == 0 and b >= 0 and d >= 0 and isinstance(c, int)
               for (e, b, bp, d), c in output.items())
    assert all(output.values())
    return sum((c*A**e*x**b*y**d for (e, b, bp, d), c in output.items()), F(0))


rng = random.Random(20261020)
cases = []
for i in range(7):
    for j in range(7):
        for e in (-5, 0, 6):
            q = -3 if (i+j) % 2 else 2
            value = q*A**e*orbit(i, z)*orbit(j, w)
            result = descend(value)
            assert realize(result) == value, (i, j, e)
            cases.append({'kind': 'orbit', 'i': i, 'j': j, 'e': e})
for trial in range(80):
    value = F(0)
    for _ in range(rng.randrange(1, 9)):
        i, j, e = rng.randrange(6), rng.randrange(6), rng.randrange(-6, 7)
        c = rng.randrange(-5, 6)
        value += c*A**e*orbit(i, z)*orbit(j, w)
    # Rational intermediate pieces cancel before validation/output integrality.
    value += (z+1/z)/2 + (z+1/z)/2 - (z+1/z)
    assert realize(descend(value)) == value, trial
    cases.append({'kind': 'mixed', 'trial': trial})

assert descend(0) == {}
assert descend(1) == {(0, 0, 0, 0): 1}
assert descend(z+1/z) == {(0, 1, 0, 0): -1}
assert descend((z+1/z)*(w+1/w)) == {(0, 1, 0, 1): 1}
assert descend(u-u) == {}
for n in range(15):
    assert sum((c*x**b for b, c in chebyshev(n).items()), F(0)) == orbit(n, z)

bad = [
    (1/(A+1), 'not Laurent'),
    (u, 'lattice'),
    (v, 'lattice'),
    (v**2, 'lattice'),
    (z, 'Weyl-invariance'),
    (2*z+1/z, 'Weyl-invariance'),
    (z*w+1/(z*w), 'Weyl-invariance'),
    (F(1)/2, 'nonintegral'),
    ((z+1/z)*(w+1/w)/2, 'nonintegral'),
]
for value, reason in bad:
    try:
        descend(value)
    except ValueError as exc:
        assert reason in str(exc), (reason, exc)
    else:
        raise AssertionError(('invalid input accepted', str(value), reason))

sources = [ROOT/'twobridge/symbolic_fusion_runtime/descent.py',
           ROOT/'twobridge/symbolic_fusion_runtime/generic.py', Path(__file__).resolve()]
receipt = {'status': 'passed', 'exact_dictionary_cases': len(cases),
           'zero_and_cancellation_cases': 5, 'chebyshev_cases': 15,
           'rejection_cases': len(bad),
           'oracle': 'Exact equality in QQ(A,u,v) after direct character substitution; independent of dictionary partition and Chebyshev recurrence.',
           'cases': cases,
           'source_hashes': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in sources}}
(ROOT/'lean/validation/skeinuv-dictionary-descent-sage-2026-10-20.json').write_text(
    json.dumps(receipt, indent=2)+'\n')
print('DICTIONARY_DESCENT_PASS', len(cases), 'exact cases;', len(bad), 'rejections; 15 Chebyshev cases')
