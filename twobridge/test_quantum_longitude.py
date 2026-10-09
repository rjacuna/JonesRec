"""Exact backend checks; synthetic slide rows are not 8_11 data."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'skein'))
from sage.all import matrix
from quantum_longitude import Y, y, t, K, SlideReducer, residue, from_bracket
from quantum_longitude import FM, tm, M, oriented_longitude, semilinear_apply
from skein2disk import bracket, trefoil_curve
from recoupling import R, A, markov_closure

# Compare the winding/matching sweep with the independently implemented 6j evaluator.
value = bracket([trefoil_curve()])
assert all(b == bp == d == 0 for _, b, bp, d in value.d)
sweep = sum(c*A**a for (a, _, _, _), c in value.d.items())
assert sweep == markov_closure([1, 1, 1], 2, 1)
print('PASS punctured-disk TL sweep agrees with exact 6j trefoil closure')

# Distinct slide rows must remain distinct: these are module, not ideal, relations.
reducer = SlideReducer(2, {2: y**2-y-t, 3: y**3-2*y-3*t})
assert reducer.reduce(y**3) == 2*y+3*t
assert reducer.reduce(y*(y**2-y-t)) != 0
assert reducer.columns([1, y]) == matrix(K, [[1, 0], [0, 1]])
for action in (lambda: reducer.reduce(y**4), lambda: residue(1/(K(t)+1)),
               lambda: SlideReducer(2, {2: (t+1)*y**2+1})):
    try:
        action()
    except ValueError:
        pass
    else:
        raise AssertionError('invalid reduction data was accepted')
print('PASS distinct slide rows, regularity checks, missing-row rejection')

# Slope extraction in the transported positive meridian convention.
# L=M and L^-1=M^-1 at t=1 are only synthetic data here.
u = matrix(K, [[K.gen(1)]])
v = matrix(K, [[K(t)*(K.gen(1)**2-2)]])
D = oriented_longitude(u, v, trace_sign=1)
assert D == matrix(FM, [[M]])
assert oriented_longitude(u, v, trace_sign=-1) == matrix(FM, [[-M]])
assert semilinear_apply(matrix(FM, [[1]]), matrix(FM, [[M]])) == matrix(FM, [[tm**2*M]])
f = FM((M+tm)/(M-1))
assert semilinear_apply(matrix(FM, [[1]]), matrix(FM, [[f]])) == matrix(FM, [[(tm**2*M+tm)/(tm**2*M-1)]])
print('PASS extraction from two peripheral slopes and semilinear coefficient shift')

# The actual rectangular geometry uses the opposite boundary orientation.
vout = matrix(K, [[K(t)**(-1)*(K.gen(1)**2-2)]])
assert oriented_longitude(u,vout,trace_sign=1,boundary_sign=-1)==matrix(FM,[[M]])
assert semilinear_apply(matrix(FM,[[1]]),matrix(FM,[[M]]),boundary_sign=-1)==matrix(FM,[[tm**(-2)*M]])
print('PASS outward boundary orientation and engine forward shift')

# Unknot calibration: a meridian-longitude slope is the meridian with one
# negative evaluator framing twist. Dividing by Delta_(N-1)'s shift ratio
# gives the reduced colored Jones forward action E(1)=1, for all t and M.
uc = matrix(K,[[-K(t)**2-K(t)**(-2)]])
vc = matrix(K,[[-K(t)**(-3)*K.gen(1)]])
Dunknot=oriented_longitude(uc,vc,trace_sign=-1,boundary_sign=-1)[0,0]
ratio=-(tm**(-2)*M-tm**2/M)/(M-1/M)
assert Dunknot==ratio
assert Dunknot/ratio==1
print('PASS exact unknot framing and reduced Jones normalization')
