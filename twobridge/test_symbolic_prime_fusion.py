"""Check whole-polynomial base change and immutable guarded resumption."""
from pathlib import Path
from tempfile import TemporaryDirectory
from sage.all import GF
import relative_fusion as F
from k811_longitude_first_jet import basis
from le_geometry import peripheral, as_curve
from skein_store import Store
from symbolic_prime_fusion import evaluate

original = (F.R, F.A, F.P)
# Includes mixed 1/2 braiding and the local 6j derivation, with formal outputs.
curves = [as_curve(peripheral(3, 1, 0)[0])] + basis(1)
generic, _ = F.evaluate(curves, [1, 2])
with TemporaryDirectory() as directory:
    store = Store(Path(directory)/'symbolic.sqlite')
    try:
        evaluate(curves, [1, 2], 1000003, store=store, max_states=0)
    except RuntimeError as error:
        assert 'complete frontier saved' in str(error)
    else:
        raise AssertionError('frontier guard did not fire')
    assert (F.R, F.A, F.P) == original
    value, task, reused = evaluate(curves, [1, 2], 1000003, store=store)
    assert not reused
    target = value.parent(); field = target.base_ring(); A = field.gen()
    def reduce_fraction(c):
        return (sum(field(GF(1000003)(a))*A**i for i,a in c.numerator().dict().items()) /
                sum(field(GF(1000003)(a))*A**i for i,a in c.denominator().dict().items()))
    expected = target({m: reduce_fraction(c) for m,c in generic.dict().items()})
    assert value == expected
    again, same_task, reused = evaluate(curves, [1, 2], 1000003, store=store)
    assert reused and same_task == task and again == value
    assert value.parent().base_ring().characteristic() == 1000003
    assert value.parent().base_ring().ring().variable_names() == ('A',)
    assert value.parent().base_ring().gen()**1000003 != value.parent().base_ring().gen()
    assert store.slots(task, 'frontier')
assert (F.R, F.A, F.P) == original
print('PASS symbolic-A 6j fusion base change, full-frontier resume, idempotence, parent restoration')
