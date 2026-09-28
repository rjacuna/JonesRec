# The engine's formulas in v = A^2 (so A^{2n} = v^n), exact over Q(v).
R.<v> = FractionField(PolynomialRing(QQ, 'v'))
def qi(n): return (v**n - v**(-n)) / (v - v**(-1))
from functools import lru_cache
@lru_cache(None)
def qf(n):
    r = R(1)
    for k in range(1, n + 1): r *= qi(k)
    return r
def loop(n): return (-1)**n * qi(n + 1)
def adm(a, b, c): return (a + b + c) % 2 == 0 and a <= b + c and b <= a + c and c <= a + b
def theta(a, b, c):
    m, n, q = (a + b - c)//2, (b + c - a)//2, (a + c - b)//2
    return (-1)**(m+n+q) * qf(m+n+q+1) * qf(m) * qf(n) * qf(q) / (qf(m+n) * qf(n+q) * qf(m+q))
def tet(a, b, e, c, d, f):
    ai = [(a+d+e)//2, (b+c+e)//2, (a+b+f)//2, (c+d+f)//2]
    bj = [(b+d+e+f)//2, (a+c+e+f)//2, (a+b+c+d)//2]
    m = max(ai); M = min(bj)
    I = R(1)
    for x in bj:
        for u in ai: I *= qf(x - u)
    E = R(1)
    for x in [a, b, c, d, e, f]: E *= qf(x)
    s = R(0)
    for k in range(m, M + 1):
        t = (-1)**k * qf(k + 1)
        for u in ai: t /= qf(k - u)
        for x in bj: t /= qf(x - k)
        s += t
    return I / E * s
def recouple(a, b, i, c, d, j):
    if adm(a, b, i) and adm(c, d, i) and adm(a, d, j) and adm(b, c, j):
        return tet(a, d, i, c, b, j) * loop(j) / (theta(a, d, j) * theta(b, c, j))
    return R(0)
def cas(e): return v**(e + 1) + v**(-(e + 1))
def channels(n, j): return [c for c in range(0, 2*n + 1, 2) if adm(c, n, j)]
def table(n, j):
    ch = channels(n, j)
    return ch, matrix(R, [[recouple(n, n, c, n, j, e) for e in ch] for c in ch])
