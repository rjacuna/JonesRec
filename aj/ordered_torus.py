"""Minimal ordered-monomial quantum torus: generators g_0 < g_1 < ... with g_i g_j = t^{Lam[i][j]} g_j g_i (i > j);
elements are dicts exponent-tuple -> coefficient in Q(t)[s^±] (s = t^kappa symbolic thread value); product in normal order."""
from sage.all import PolynomialRing, QQ, FractionField, LaurentPolynomialRing
Rts = FractionField(PolynomialRing(QQ, 't,s')); t, s = Rts.gens()
class OT(object):
    def __init__(self, names, Lam): self.names = names; self.Lam = Lam; self.n = len(names)
    def mul(self, A, B):
        out = {}
        for e1, c1 in A.items():
            for e2, c2 in B.items():
                E = sum(self.Lam[i][j] * e1[i] * e2[j] for i in range(self.n) for j in range(i))
                k = tuple(a + b for a, b in zip(e1, e2)); out[k] = out.get(k, 0) + c1 * c2 * t ** E
        return {k: v for k, v in out.items() if v != 0}
    def add(self, A, B, cb=1):
        out = dict(A)
        for k, v in B.items(): out[k] = out.get(k, 0) + cb * v
        return {k: v for k, v in out.items() if v != 0}
    def conj(self, gi, A):
        """g_i A g_i^{-1}"""
        out = {}
        for e, c in A.items():
            E = sum((self.Lam[gi][j] if gi > j else -self.Lam[j][gi]) * e[j] for j in range(self.n) if j != gi)
            out[e] = c * t ** E
        return out
    def show(self, A):
        return ' + '.join('(%s)*%s' % (c, '*'.join('%s^%d' % (nm, e) for nm, e in zip(self.names, k) if e) or '1') for k, c in sorted(A.items()))
    def subs_s(self, A, val):
        return {k: c.subs(s=val) if hasattr(c, 'subs') else c for k, c in A.items()}
if __name__ == '__main__':
    # 3_1: order M < L < r < Y ; L M = t^2 M L ; Y L = t^-2 L Y ; Y r = t^2 r Y ; Y M = M Y ; r central w.r.t. M, L
    T = OT(['M', 'L', 'r', 'Y'], [[0, 0, 0, 0], [2, 0, 0, 0], [0, 0, 0, 0], [0, -2, 2, 0]])
    M, L, r, Y = (0, 1, 2, 3)
    def mono(c, **e):
        return {tuple(e.get(nm, 0) for nm in T.names): c}
    B1 = T.add(T.add(mono(t ** 10, M=-4, L=1, r=-1), mono(t ** 14, r=-1, Y=1)), mono(t ** 3))
    B2 = T.add(T.add(mono(t ** -9, M=6, L=-1, Y=-1), mono(t ** -10, M=2, r=1, Y=-1)), mono(t ** 3))
    # B1 = t^14 r^-1 (Y + Y1)  =>  Y1 = t^-14 r (B1 - t^14 r^-1 Y)
    Y1 = T.mul(mono(t ** -14, r=1), T.add(B1, mono(t ** 14, r=-1, Y=1), -1))
    print("Y1 =", T.show(Y1))
    C = T.add(mono(t ** -9, M=6, L=-1), mono(t ** -10, M=2, r=1))
    G = T.add(T.conj(Y, C), T.mul(mono(t ** 3), Y1), -1)          # Y B2 = Ad_Y(C) + t^3 Y = Ad_Y(C) - t^3 Y1 mod <Y + Y1>
    print("G = Y*B2 mod <Y+Y1> =", T.show(G))
    Gs = T.subs_s({k: v for k, v in G.items()}, s)                  # keep s symbolic: substitute r -> s (r is left of Y in normal order)
    Gs = {}
    for k, v in G.items():
        k2 = list(k); c = v * s ** k2[r]; k2[r] = 0; Gs[tuple(k2)] = Gs.get(tuple(k2), 0) + c
    H = T.mul(mono(t ** 7, M=4, L=1), Gs)
    print("t^7 M^4 L G (r -> s) =", T.show(H))
    ref = T.mul(T.add(mono(t ** 11, M=4), mono(1, L=1)), T.add(mono(t ** 3, M=6), mono(-1, L=1)))
    print("BJ (1.7) =", T.show(ref))
    ratios = {k: H[k] / ref[k] for k in ref}
    print("ratios H/(1.7):", {T.names[0] + str(k): str(v) for k, v in ratios.items()})
