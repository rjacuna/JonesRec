"""Exact structural round-trip checks without rational cross multiplication.

Equality of numerator and denominator separately is sufficient for equality
of fractions. This deliberately checks the literal representation preserved
by a save/load round trip; it does not certify any source identity.
"""
from sage.all import QQ, PolynomialRing, matrix, vector, dumps, loads
from sage.rings.fraction_field_element import FractionFieldElement
from sage.rings.polynomial.polynomial_element import Polynomial
from sage.rings.polynomial.multi_polynomial import MPolynomial
from sage.matrix.matrix0 import Matrix
from sage.modules.free_module_element import FreeModuleElement
from sage.rings.rational import Rational


def atomic_literal_save(path, payload):
    from pathlib import Path
    from streaming_sage_pickle import save, load
    path=Path(path)
    temporary=path.with_name(path.stem+'_literal_writing.sobj')
    if path.exists() or temporary.exists():
        raise ValueError('preserve existing literal certificate or interrupted shard')
    save(payload,str(temporary))
    if not literal_equal(load(str(temporary)),payload):
        raise ArithmeticError('literal coefficient certificate save/load differs')
    temporary.replace(path)


def literal_equal(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(literal_equal(value, b[key]) for key, value in a.items())
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(literal_equal(x, y) for x, y in zip(a, b))
    if isinstance(a, FractionFieldElement):
        return (a.parent() == b.parent() and literal_equal(a.numerator(), b.numerator())
                and literal_equal(a.denominator(), b.denominator()))
    if isinstance(a, Rational):
        return a.numerator() == b.numerator() and a.denominator() == b.denominator()
    if isinstance(a, (Polynomial, MPolynomial, Matrix)):
        return a.parent() == b.parent() and literal_equal(a.dict(), b.dict())
    if isinstance(a, FreeModuleElement):
        return a.parent() == b.parent() and literal_equal(a.list(), b.list())
    return bool(a == b)


def self_test():
    P = PolynomialRing(QQ, ['v','N'])
    F = P.fraction_field()
    v, n = map(F, P.gens())
    Y = PolynomialRing(F, 'Y')
    y = Y.gen()
    f = (v+n)/(v*n+1)
    payload = dict(rows={0:{1:f}}, history=[(0, f)], polynomial=(y-f)**3,
        nested=Y.fraction_field()(y-f)/(y+f),
        matrix=matrix(F, [[f,0],[0,1/f]]), vector=vector(F, [f,0,1/f]))
    from random import Random
    payload['binary_frames']=Random(17).randbytes(150000)
    restored = loads(dumps(payload))
    assert literal_equal(payload, restored)
    restored['rows'][0][1] += 1
    assert not literal_equal(payload, restored)
    restored = loads(dumps(payload))
    restored['matrix'][0,1] = 1
    assert not literal_equal(payload, restored)
    restored = loads(dumps(payload))
    restored['nested'] += 1
    assert not literal_equal(payload, restored)
    assert not literal_equal([1], (1,))
    assert not literal_equal({1:1}, {2:1})
    from tempfile import TemporaryDirectory
    from pathlib import Path
    from sage.all import load
    rejections=0
    with TemporaryDirectory() as folder:
        legacy=Path(folder)/'legacy.sobj'
        legacy.write_bytes(dumps(payload))
        from streaming_sage_pickle import load as streaming_load
        assert literal_equal(streaming_load(legacy),payload)
        destination=Path(folder)/'certificate.sobj'
        atomic_literal_save(destination,payload)
        assert literal_equal(load(str(destination)),payload)
        original=destination.read_bytes()
        try:atomic_literal_save(destination,restored)
        except ValueError:rejections+=1
        else:raise AssertionError('completed certificate was overwritten')
        assert destination.read_bytes()==original
        interrupted=Path(folder)/'interrupted.sobj'
        shard=interrupted.with_name(interrupted.stem+'_literal_writing.sobj')
        shard.write_bytes(b'preserved interrupted attempt')
        try:atomic_literal_save(interrupted,payload)
        except ValueError:rejections+=1
        else:raise AssertionError('interrupted shard was overwritten')
        assert shard.read_bytes()==b'preserved interrupted attempt'
    print({'literal_serialization_roundtrip': True, 'mutations_rejected': 5,
        'immutable_save_rejections':rejections})


if __name__ == '__main__':
    self_test()
