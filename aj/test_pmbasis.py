"""Lean unit checks for aj/pmbasis.py (polynomial products, grouped storage, chunked mode, PM-Basis on a known kernel).
Run from the repo root:  sage -python aj/test_pmbasis.py"""
import sys; sys.path.insert(0, 'aj')
import numpy as np
from pmbasis import *
p, g = NTT_PRIMES[0]; ntt = NTT(p, g); rng = np.random.RandomState(3)
A = rng.randint(0, p, size=(9, 5, 4)).astype(np.int64); B = rng.randint(0, p, size=(6, 4, 3)).astype(np.int64)
Cn = np.zeros((14, 5, 3), dtype=object)
for i in range(9):
    for j in range(6): Cn[i + j] += A[i].astype(object) @ B[j].astype(object)
Cn = (Cn % p).astype(np.int64)
C = polymul(ntt, A, B); print('polymul dense ok:', np.array_equal(C, Cn))
# grouped A with unequal row degrees: rows 0,1 degree 8, rows 2,3,4 degree 2
A2 = A.copy(); A2[3:, 2:, :] = 0
Cn2 = np.zeros((14, 5, 3), dtype=object)
for i in range(9):
    for j in range(6): Cn2[i + j] += A2[i].astype(object) @ B[j].astype(object)
Cn2 = (Cn2 % p).astype(np.int64)
G = regroup([(np.arange(5), A2)], 5, 4, np.array([8, 8, 2, 2, 2]))
print('groups:', [(list(r), C_.shape) for r, C_ in G.groups])
print('polymul grouped ok:', np.array_equal(polymul(ntt, G, B), Cn2), '| slice ok:', np.array_equal(polymul(ntt, G, B, out_lo=3, out_hi=9), Cn2[3:9]))
deg = np.array([max(d for d in range(14) if Cn2[d, i].any()) for i in range(5)])
R = polymul_rows(ntt, G, B, deg); print('polymul_rows grouped ok:', np.array_equal(R.to_dense()[:14], Cn2[:R.degree() + 1]) and np.array_equal(R.to_dense(), Cn2[:R.degree() + 1]))
R2 = polymul_rows(ntt, G, GPoly.from_dense(B), deg, dense_out=True); print('polymul_rows dense_out ok:', np.array_equal(R2, Cn2[:R2.shape[0]]))
import pmbasis as pm; pm.MEM_ENTRIES = 40
R3 = polymul_rows(ntt, G, B, deg); print('chunked mode ok:', np.array_equal(R3.to_dense(), Cn2[:R3.degree() + 1]))
pm.MEM_ENTRIES = int(2.5e8)
m, n, sigma = 6, 2, 40
F = rng.randint(0, p, size=(sigma, m, n)).astype(np.int64)
P, rdeg = pmbasis(ntt, F, sigma, np.zeros(m, dtype=np.int64), base=4)
print('pmbasis PF=0:', not polymul(ntt, P, F)[:sigma].any(), 'sum rdeg', rdeg.sum(), 'grouped degrees', [(len(r), C_.shape[0] - 1) for r, C_ in P.groups])
