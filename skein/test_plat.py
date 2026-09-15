import time
from recoupling import *
# 4-plats sigma_2^{c1} sigma_1^{-c2} sigma_2^{c3} ... (SkeinA convention) for b(p,q): 3_1 = b(3,1) -> [3]; 4_1 = b(5,3) -> [1,1,2]; 5_2 = b(7,3) -> [2,3]? use odd-length cf: 7/3 = 2 + 1/3 -> [2,3] even length; 7/3 = 2 + 1/(2 + 1/1) -> [2,2,1]
def plat_word(cf):
    w = []
    for i, c in enumerate(cf):
        gen = 2 if i % 2 == 0 else 1
        sgn = 1 if i % 2 == 0 else -1
        w += [sgn * gen] * abs(c) if c > 0 else [-sgn * gen] * abs(c)
    return w
for name, cf, braid, m in (('3_1', [3], [1, 1, 1], 2), ('4_1', [1, 1, 2], [1, -2, 1, -2], 3), ('5_2', [2, 2, 1], [-1, 2, -3, 2, 2, 1, 2, 3, 2], 4)):
    for N in (2, 3):
        col = N - 1
        pl = plat_closure(plat_word(cf), 4, col)
        mk = markov_closure(braid, m, col)
        # compare up to framing: ratio should be a unit (+-A^k)
        r = R(pl) / R(mk)
        print("%s N=%d: plat/markov = %s" % (name, N, r))
t0 = time.time()
for N in (5, 10, 20, 30):
    t1 = time.time(); v = coloured_jones_le([1, -2, 1, -2], 3, N); print("4_1 N=%d: %.2f s, %d terms" % (N, time.time() - t1, len(to_laurent(v).dict())))
for N in (5, 10, 15):
    t1 = time.time(); v = coloured_jones_le([-1, 2, 2, 2, -1, 2, 2, 2], 3, N); print("8_5 N=%d: %.2f s, %d terms" % (N, time.time() - t1, len(to_laurent(v).dict())))
