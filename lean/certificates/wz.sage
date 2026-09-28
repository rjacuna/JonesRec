load('sixj.sage')
def F(g, L, t):
    m = g + L; M = m + g
    if t < 0 or t > L: return R(0)
    return qi(2*g + 2*t + 1) * qf(2*g + t) * qf(m)**2 * qf(M) * qf(L) * qf(2*m + g + 1) / (
        qf(M + 1 + t) * qf(M + g + 1 + t) * qf(L - t) * qf(m - t) * qf(t) * qf(2*m) * qf(g))
ok = all(sum(F(g, L, t) for t in range(L + 1)) == 1 for g in range(0, 4) for L in range(0, 5))
print('normalisation identity sums to 1 for g<4, L<5:', ok)
# and it is the engine's lambda: compare with (U^2)[last,last] via the table for a few (n, j)
for (n, j) in [(6, 4), (4, 8), (7, 5)]:
    p = (n + j) // 2; g = abs(n - p); m = min(n, p)
    ch, U = table(n, j); Lr = len(ch) - 1
    lam = sum(U[Lr, k] * U[k, Lr] for k in range(len(ch)))
    print(n, j, 'lambda =', lam, ' L =', m - g)
