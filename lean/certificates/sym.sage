load('sixj.sage')
def normD(n, j, c): return loop(c) / (theta(n, n, c) * theta(n, j, c))
def alU(n, p, a): return (v - 1/v)**2 * qi(n - a) * qi(p - a)
def gaU(n, p, a): return (v - 1/v)**2 * qi(a)**2 * qi(a - n + p) * qi(a + n - p) * qi(n + a + 1) * qi(p + a + 1) / (qi(2*a - 1) * qi(2*a)**2 * qi(2*a + 1))
ok = True
for (n, j) in [(4, 4), (4, 2), (5, 3), (6, 4), (5, 7), (7, 5), (6, 6), (3, 7), (8, 2)]:
    p = (n + j) // 2
    ch = channels(n, j); As = [c // 2 for c in ch]
    for a in As[:-1]:
        lhs = normD(n, j, 2*a) * alU(n, p, a)
        rhs = normD(n, j, 2*a + 2) * gaU(n, p, a + 1)
        if lhs != rhs: ok = False; print('SYM FAIL', n, j, a, factor(lhs / rhs))
    _, U = table(n, j)
    if U * U != 1: ok = False; print('U^2 != 1', n, j)
print('symmetrisation D(a) al(a) = D(a+1) ga(a+1) and U^2 = I:', ok)
