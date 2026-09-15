import time
from recoupling import *
def plat_word(cf):
    w = []
    for i, c in enumerate(cf):
        gen = 2 if i % 2 == 0 else 1
        sgn = 1 if i % 2 == 0 else -1
        w += [sgn * gen if c > 0 else -sgn * gen] * abs(c)
    return w
for name, cf, braid, m in (('3_1', [3], [1, 1, 1], 2), ('4_1', [1, 1, 2], [1, -2, 1, -2], 3), ('5_2', [2, 2, 1], [-1, 2, -3, 2, 2, 1, 2, 3, 2], 4)):
    for N in (2, 3):
        col = N - 1
        t1 = time.time(); pl = plat_closure(plat_word(cf), 4, col); t2 = time.time(); mk = markov_closure(braid, m, col); t3 = time.time()
        print("%s N=%d: plat/markov = %s   (plat %.2fs, markov %.2fs)" % (name, N, R(pl) / R(mk), t2 - t1, t3 - t2), flush=True)
for N in (10, 15, 20):
    t1 = time.time(); v = plat_closure(plat_word([1, 1, 2]), 4, N - 1); print("4_1 plat N=%d: %.1f s, %d terms" % (N, time.time() - t1, len(to_laurent(v * qint(N) / qint(N)).dict()) if False else len(R(v).numerator().dict())), flush=True)
