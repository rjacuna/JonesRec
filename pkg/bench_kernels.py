"""Two-minute kernel benchmark for pmbasis.py on the current machine/backend (PM_BACKEND=numpy|cupy, PM_THREADS).
Reference on the development machine (Apple M-series, 8 threads, numpy/Accelerate):
  batched GEMM mod p: 196 GFLOPS single thread, ~420 GFLOPS 8 threads;  NTT wide batch: 0.39 ns per element-stage (8 threads)."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import pmbasis as pm
p, g = pm.NTT_PRIMES[0]
print("backend:", pm.BACKEND, "| threads:", pm.NTHREADS, "| GPU:", pm.GPU, "| NTT:", pm.NTT_MODE)
if pm.GPU:
    import cupy
    d = cupy.cuda.Device(); print("device:", cupy.cuda.runtime.getDeviceProperties(d.id)['name'].decode() if isinstance(cupy.cuda.runtime.getDeviceProperties(d.id)['name'], bytes) else cupy.cuda.runtime.getDeviceProperties(d.id)['name'], "| memory GB:", d.mem_info[1] / 1e9)
rng = np.random.RandomState(0)
L, m = 64, 619
X = rng.randint(0, p, size=(L, m, m)).astype(np.int64); Y = rng.randint(0, p, size=(L, m, m)).astype(np.int64)
Xd, Yd = pm.dev(X), pm.dev(Y)
Z = pm.host(pm.mm_dev(p, Xd, Yd))                                   # warm-up
t0 = time.time(); Z = pm.host(pm.mm_dev(p, Xd, Yd)); dt = time.time() - t0
ref = (X[0].astype(object) @ Y[0].astype(object)) % p
print("batched GEMM mod p, %d x (%dx%d): %.3f s = %.1f GFLOPS; exact: %s" % (L, m, m, dt, 6 * L * m ** 3 / dt / 1e9, np.array_equal(Z[0], ref.astype(np.int64))))
ntt = pm.NTT(p, g)
for (Lt, M) in ((2048, m * 47), (16384, m * 4)):
    a = rng.randint(0, p, size=(Lt, M)).astype(np.int64); ad = pm.dev(a)
    b = pm.host(ntt.transform_dev(ad))                                # warm-up
    t0 = time.time(); b = ntt.transform_dev(pm.dev(a)); c = pm.host(ntt.transform_dev(b, inverse=True)); dt = time.time() - t0
    print("NTT %d x %d columns, forward+inverse: %.3f s = %.2f ns per element-stage; roundtrip ok: %s" % (Lt, M, dt, dt / (2 * Lt * M * (Lt.bit_length() - 1)) * 1e9, np.array_equal(a, c)))
