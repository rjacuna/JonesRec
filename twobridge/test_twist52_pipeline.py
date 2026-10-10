"""Exact 5_2 operator-on-skein checks and negative convention controls."""
import argparse
import sys
from sage.all import matrix, vector, identity_matrix
from twist52_pipeline import RUN, ROOT, DEFAULT_DB, compute, mirror_coefficient
from skein_store import Store
from quantum_longitude import FM, tm, M, semilinear_apply
from figure_eight_pipeline import cyclic_relation


def run(replay=False):
    if replay:
        compute(DEFAULT_DB)
    record = Store(DEFAULT_DB).get(RUN,'matrix',0)
    if record is None:
        raise ValueError('run twist52_pipeline.py first')
    assert record['design']['presentation'] == [7,5]
    assert record['minimum_peripheral_order'] == 4
    D = matrix(FM,[[FM(c) for c in row] for row in record['skein_D']])
    inverse = matrix(FM,[[FM(c) for c in row] for row in record['skein_inverse']])
    E = matrix(FM,[[FM(c) for c in row] for row in record['reduced_E']])
    geometric = matrix(FM,[[FM(c) for c in row] for row in record['geometric_skein_D']])
    assert geometric.apply_map(mirror_coefficient) == D
    assert D.apply_map(mirror_coefficient) == geometric
    for A,B,sign in ((D,inverse,-1),(inverse,D,1)):
        assert matrix(FM,4,4,lambda i,j:
                      semilinear_apply(A,B.column(j),sign)[i]) == identity_matrix(FM,4)
    relation,C = cyclic_relation(E)
    assert C.det() != 0
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    u,meta = OpStore().best('5_2','A')
    assert meta['ord'] == 4
    def coefficients(index_correction=True):
        return [sum((FM(c)*tm**(-4*(e-j if index_correction else e))*M**(2*j)
                     for (b,j,e),c in u.items() if b==i),FM(0)) for i in range(5)]
    a = coefficients()
    assert [c/a[-1] for c in a] == relation
    zero = vector(FM,[0]*4)
    v = vector(FM,[1,0,0,0])
    orbit = [v]
    for j in range(4):
        orbit.append(semilinear_apply(E,orbit[-1],-1))
    assert sum((c*w for c,w in zip(a,orbit)),zero) == zero
    assert sum((c*w for c,w in zip(coefficients(False),orbit)),zero) != zero
    bad = list(a); bad[0] += 1
    assert sum((c*w for c,w in zip(bad,orbit)),zero) != zero
    wrong_orbit = [v]
    for j in range(4):
        wrong_orbit.append(semilinear_apply(E,wrong_orbit[-1],1))
    assert sum((c*w for c,w in zip(a,wrong_orbit)),zero) != zero
    print('PASS 5_2 stored polynomial kills exact quantum empty-skein orbit; '
          'cyclic rank four; both inverse identities; involutive mirror transport; '
          'wrong index, twist and coefficient rejected')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    run(parser.parse_args().replay)
