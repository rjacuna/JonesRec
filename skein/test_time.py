import time, sys
from recoupling import *
for N in (3, 4, 5, 6, 7, 8):
    t1 = time.time(); v = coloured_jones_le([1, -2, 1, -2], 3, N); dt = time.time() - t1
    print("4_1 N=%d: %.2f s, %d terms" % (N, dt, len(to_laurent(v).dict())), flush=True)
