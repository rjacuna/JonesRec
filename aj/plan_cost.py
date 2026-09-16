"""Cost model for running PM-Basis primes, optimised by gradient descent per hardware option.

Time of one prime on hardware h with k primes sharing it and W fit windows (Amdahl decomposition measured on 6_1):
    T(k, W) = T0 * scale(W) * [ (f_ntt/r_ntt + f_gemm/r_gemm) * sat(k*rho) + (f_host/r_host) * sat(2k/C) ]
  f_*   : fractions of the laptop run (6_1: NTT 0.57, GEMM 0.22, host 0.21; 8_5: rescaled, GEMM ~ m^3, NTT ~ m^2 log)
  r_*   : speed of the hardware relative to this laptop for each part (GPU numbers are estimates, untested)
  rho   : fraction of a prime's time spent on the accelerator at k=1 (so k*rho >= 1 saturates it)
  C     : cores available to the host-side Python parts (2 per prime); sat(x) = smooth max(1, x)
  scale(W): W * sigma(W) / (W_ref * sigma(W_ref)), sigma(W) = 4 (W+order)^2 + Mdeg*W + 800   (order of the approximant)
Constraint (separation): equations over unknowns W*degF(W)/m >= 2*D_true (degF = q-breadth of the largest window), as a log-barrier.
Objective per hardware: cost per prime = price * T(k, W) / k  (k primes share the hourly price), minimised over (k, W).
Then: total cost and wall time for one pilot (full box) + n reduced primes (cells from the pilot), over the hardware list.
    sage -python plan_cost.py [--primes 12]
"""
import sys, math
import numpy as np
n_primes = int(sys.argv[sys.argv.index('--primes') + 1]) if '--primes' in sys.argv else 12

# hardware: name, price $/h, r_ntt, r_gemm, r_host, cores for host parts, k_max (memory), note
HW = [
    ('this laptop (M-series, 8 thr)',        0.0,  1.0,  1.0,  1.0,  18, 2,  'reference; k<=2 by RAM'),
    ('c7a.16xlarge spot (32 cores)',         1.2,  1.8,  1.6,  0.8,  32, 6,  'CPU only: NTT bandwidth-shared'),
    ('RunPod A100 80GB community (8 vCPU)',  1.2, 15.0, 50.0,  0.8,   8, 6,  'fused NTT, cuBLAS fp64 tensor cores'),
    ('RunPod A100 80GB secure (12 vCPU)',    1.6, 15.0, 50.0,  0.8,  12, 8,  ''),
    ('RunPod H100 PCIe (16 vCPU)',           2.0, 28.0, 90.0,  0.9,  16, 8,  ''),
    ('RunPod H100 SXM (24 vCPU)',            2.7, 35.0,110.0,  0.9,  24, 10, ''),
    ('Colab Pro A100 (PAYG units, 1 sess.)', 1.25,15.0, 50.0,  0.7,   4, 1,  'one session, no packing'),
    # AWS (us-east-1, list prices from memory; P4/P5 were cut in 2025; spot ~30-40% of list). Host ratio: x86 server cores ~0.6-0.8 of the laptop core.
    ('AWS p3.2xlarge on-demand (1 V100, 4 cores)',   3.06, 10.0, 25.0, 0.6,   4, 2,  'V100: fp64 7.8 TF, 900 GB/s; 16 GB -> PM_GPU_MEM 6e9'),
    ('AWS p3.2xlarge spot (1 V100, 4 cores)',        1.0,  10.0, 25.0, 0.6,   4, 2,  ''),
    ('AWS p4d per GPU, spot (A100 40GB, 6 cores)',   1.4,  15.0, 50.0, 0.7,   6, 5,  'p4d.24xlarge spot ~$11/h / 8 GPUs; needs >=8 primes to use the box'),
    ('AWS p4d per GPU, on-demand',                   4.1,  15.0, 50.0, 0.7,   6, 5,  ''),
    ('AWS c7a.16xlarge spot (32 cores, CPU only)',   1.2,  1.8,  1.6,  0.8,  32, 6,  ''),
    ('AWS c7a.48xlarge spot (96 cores, CPU only)',   3.6,  2.6,  4.0,  0.8,  96, 12, 'bandwidth-bound NTT: ~460 GB/s shared'),
]
KNOTS = {
    # name: T0 at laptop (s, k=1, W_ref), fractions (ntt, gemm, host), order, Mdeg, cells m, W_ref, D_true, pilot/reduced cell ratio
    '6_1': dict(T0=510.0,  f=(0.57, 0.22, 0.21), order=5,  Mdeg=28, m=174, Wref=36, Dtrue=59,  reduced=0.75),
    '8_5': dict(T0=12500., f=None,               order=10, Mdeg=84, m=619, Wref=52, Dtrue=600, reduced=0.65),
}
# 8_5 fractions: rescale the 6_1 fractions by the size dependence (GEMM ~ m^3, NTT ~ m^2 log m, host ~ m^2)
m6, m8 = 174.0, 619.0
g = 0.22 * (m8 / m6) ** 3; nt = 0.57 * (m8 / m6) ** 2 * math.log(m8) / math.log(m6); h = 0.21 * (m8 / m6) ** 2
tot = g + nt + h; KNOTS['8_5']['f'] = (nt / tot, g / tot, h / tot)

def softmax1(x, beta=8.0):
    """smooth max(1, x)"""
    return np.logaddexp(0.0, beta * (x - 1.0)) / beta + 1.0
def degF(W, K): return 4.0 * (W + K['order']) ** 2 + K['Mdeg'] * W        # q-breadth of the largest window's column
def sigma(W, K): return degF(W, K) + 800.0
def T_prime(k, W, hw, K, cells_scale=1.0):
    price, r_ntt, r_gemm, r_host, C, kmax = hw[1:7]
    f_ntt, f_gemm, f_host = K['f']
    acc = f_ntt / r_ntt + f_gemm / r_gemm; host = f_host / r_host
    rho = acc / (acc + host)
    scale = (W * sigma(W, K)) / (K['Wref'] * sigma(K['Wref'], K))
    # cell scaling (reduced box after the pilot): GEMM ~ m^3, NTT/host ~ m^2
    cs = np.array([cells_scale ** 2, cells_scale ** 3, cells_scale ** 2])
    acc_s = f_ntt * cs[0] / r_ntt + f_gemm * cs[1] / r_gemm; host_s = f_host * cs[2] / r_host
    return K['T0'] * scale * (acc_s * softmax1(k * rho) + host_s * softmax1(2.0 * k / C))
def objective(x, hw, K, cells_scale):
    """x = (log k, log W): cost per prime in $ + barrier for the separation constraint and k <= kmax"""
    k, W = np.exp(x[0]), np.exp(x[1])
    price, kmax = hw[1], hw[6]
    cost = (price if price > 0 else 0.02) * T_prime(k, W, hw, K, cells_scale) / 3600.0 / k       # laptop: nominal 2c/h
    gen = W * degF(W, K) / (K['m'] * cells_scale); need = 2.0 * K['Dtrue']      # equations (W windows x q-breadth) vs unknowns (cells x degree), factor 2 for separation
    barrier = -1e-3 * (np.log(np.maximum(gen - need, 1e-9)) + np.log(np.maximum(kmax + 0.5 - k, 1e-9)) + np.log(np.maximum(k - 0.5, 1e-9)))
    return np.log(cost) + barrier          # log-cost: scale-free, so the barrier weight means the same for every price
def grad_descent(hw, K, cells_scale, iters=4000, lr=0.05):
    x = np.array([0.0, math.log(K['Wref'])]); eps = 1e-5
    for it in range(iters):
        gvec = np.zeros(2)
        for i in range(2):
            d = np.zeros(2); d[i] = eps
            gvec[i] = (objective(x + d, hw, K, cells_scale) - objective(x - d, hw, K, cells_scale)) / (2 * eps)
        x -= lr * gvec / (1.0 + np.linalg.norm(gvec))
    k = int(round(min(max(np.exp(x[0]), 1), hw[6]))); W = int(round(np.exp(x[1])))
    # keep W feasible after rounding
    while W * degF(W, K) / (K['m'] * cells_scale) < 2 * K['Dtrue']: W += 1
    return k, W
for name, K in KNOTS.items():
    print("\n=== %s: T0 = %.0f s on the laptop (W=%d, %d cells), fractions ntt/gemm/host = %.2f/%.2f/%.2f, D_true ~ %d, %d reduced primes after the pilot" % (
        name, K['T0'], K['Wref'], K['m'], *K['f'], K['Dtrue'], n_primes))
    print("%-38s %4s %4s %9s %9s %9s %9s %9s" % ('hardware', 'k', 'W', 'T_prime', '$/prime', 'pilot h', 'total $', 'wall h'))
    rows = []
    for hw in HW:
        k, W = grad_descent(hw, K, K['reduced'])
        kp, Wp = grad_descent(hw, K, 1.0)                     # pilot: full box, its own optimum (k=1 makes sense for a pilot)
        Tp = float(T_prime(1, Wp, hw, K, 1.0)); Tr = float(T_prime(k, W, hw, K, K['reduced']))
        price = hw[1] if hw[1] > 0 else 0.02
        cost_pilot = price * Tp / 3600; cost_red = price * Tr / 3600 / k * n_primes
        rounds = math.ceil(n_primes / k); wall = (Tp + rounds * Tr) / 3600
        rows.append((cost_pilot + cost_red, hw[0], k, W, Tr / 60, price * Tr / 3600 / k, Tp / 3600, wall))
        print("%-38s %4d %4d %7.0f m %9.2f %9.2f %9.2f %9.1f" % (hw[0], k, W, Tr / 60, price * Tr / 3600 / k, Tp / 3600, cost_pilot + cost_red, wall))
    paid = [r for r in rows if not r[1].startswith("this laptop")]; best = min(paid); fast = min(paid, key=lambda r: r[7])
    print("cheapest paid: %s (k=%d, W=%d): total $%.2f, wall %.1f h;  fastest: %s: %.1f h for $%.2f" % (best[1], best[2], best[3], best[0], best[7], fast[1], fast[7], fast[0]))
