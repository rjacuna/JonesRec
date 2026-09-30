import pickle
from sage.all import ZZ, GF, PolynomialRing, prime_range
P = pickle.load(open('prep.pkl', 'rb'))
A1 = P['A1']
Zm = PolynomialRing(ZZ, 'M')
e = [Zm(l) for l in A1]
r = 13
res = []
for M0 in range(2, 12):
    ev = [ZZ(p(M0)) for p in e]
    c = ev[r]
    if c == 0: continue
    for p in prime_range(3, 400):
        if c % p == 0: continue
        F = GF(p)
        Fy = PolynomialRing(F, 'Y')
        Ft = Fy([F(ev[i]) * F(c) ** (r - 1 - i) for i in range(r)] + [F(1)])
        pat = sorted(f.degree() for f, m in Ft.factor() for _ in range(m))
        if pat == [1, 1, 1, 10]:
            res.append((p, M0, [(f, m) for f, m in Ft.factor()]))
res.sort()
for p, M0, fs in res[:6]:
    print(p, M0, fs)
