"""Reject invalid propagation, transposes, identities, and immutable overwrites."""
import copy
import json
import tempfile
from pathlib import Path
from sage.all import QQ,PolynomialRing,vector
from annihilation_trace import ForwardTrace,ore_product,ore_divide
from newton_trace_intertwiner import orbit_nonzero
from skein_store import Store
from trefoil_pipeline import ROOT


def check():
    record=json.loads((ROOT/'aj/data/figure_eight_C_trace_solution_0bb6d19ec10a2a6c.json').read_text())
    S=ForwardTrace(record['U_polynomial_in_z'],['1','-t^2-t^-2','(-t^2-t^-2)^2'])
    S.verify_transition()
    # Check original trace computation, including all zero-extension boundaries.
    actual=S.prefix(6)
    assert all(v[0]==1 for v in actual)
    original=S.T[0,0];S.T[0,0]+=1
    try:S.verify_transition()
    except ValueError:pass
    else:raise AssertionError('corrupted transition accepted')
    S.T[0,0]=original
    # A nowhere-zero leading coefficient is required even for a valid recurrence.
    try:S.regular(S.s-1,True)
    except ValueError:pass
    else:raise AssertionError('singular leading coefficient accepted')
    # R H f=0 does not imply H f=0 without the residual initial zeros.
    shift=S.shift;zero=S.K(0);H=[S.K(-2),S.K(1)];R=[S.K(-1),S.K(1)]
    P=ore_product(R,H,shift,zero)
    assert sum(P)==0 and sum(H)==-1
    quot,rem=ore_divide(P,H,shift,zero)
    assert quot==R and not rem
    # The Ore product must twist coefficients rather than multiply commutatively.
    assert ore_product([zero,S.K(1)],[S.s],shift,zero)==[zero,S.q*S.s]
    with tempfile.TemporaryDirectory() as directory:
        store=Store(Path(directory)/'check.sqlite')
        prefix=S.prefix(6,store,'check')
        assert prefix==actual and S.prefix(6,store,'check')==actual
        store.put('check','immutable',0,{'value':1})
        try:store.put('check','immutable',0,{'value':2})
        except ValueError:pass
        else:raise AssertionError('immutable history overwritten')
    print('PASS original trace boundaries, transition corruption, singular leading rejection, residual counterexample, Ore twist, prefix replay and immutable conflicts',flush=True)


if __name__=='__main__':check()
