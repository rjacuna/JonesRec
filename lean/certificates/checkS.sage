load('sixj.sage')
def rf(m): return 0 if m < 0 else 1 / qf(m)
def Ssum(n, p, a, b):
    A = [n + a, p + a, p + b, n + b]; Bs = [p + a + b, n + a + b, n + p]
    s = R(0)
    for k in range(0, 4 * (n + p) + 10):
        t = (-1)**k * qf(k + 1)
        for u in A: t *= rf(k - u)
        for w_ in Bs: t *= rf(w_ - k)
        s += t
    return s
def alp(n, p, a): return (v - 1/v)**2 * qi(a + 1)**2 * qi(a + 1 + p - n) * qi(a + 1 + n - p) / (qi(2*a + 1) * qi(2*a + 2))
def gap(n, p, a): return (v - 1/v)**2 * qi(n + a + 1) * qi(p + a + 1) * qi(n - a + 1) * qi(p - a + 1) / (qi(2*a) * qi(2*a + 1))
for (n, j) in [(4, 4), (5, 3), (6, 4), (5, 7)]:
    p = (n + j) // 2
    ch = channels(n, j); As = [c // 2 for c in ch]
    # check that Tet = h(a) h(b) S / const, i.e. the raw sum matches the engine's tet up to separable factors
    for a in As[1:-1]:
        betas = set()
        for b in As:
            x = v**(2*b + 1) + v**(-(2*b + 1))
            S0, Sp, Sm = Ssum(n, p, a, b), Ssum(n, p, a + 1, b), Ssum(n, p, a - 1, b)
            if S0 == 0: continue
            be = (x * S0 - alp(n, p, a) * Sp - gap(n, p, a) * Sm) / S0
            betas.add(be)
        print(n, j, 'a', a, 'distinct betas over columns:', len(betas))
