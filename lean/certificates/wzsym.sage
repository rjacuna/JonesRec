Bb.<v, N, P, G> = PolynomialRing(QQ)
K1 = Bb.fraction_field()
RT.<X> = PolynomialRing(K1); FT = RT.fraction_field()
vv = K1(v)
def Vp(s=0, n=0, p=0, g=0, c=0): return FT(X)**s * K1(N)**n * K1(P)**p * K1(G)**g * vv**c
def qi(**kw):
    x = Vp(**kw); return (x - 1/x) / (vv - 1/vv)
def shiftX(f): return FT(f.numerator()(vv*X)) / FT(f.denominator()(vv*X))
rho = qi(s=2, c=3) / qi(s=2, c=1) * qi(s=1, g=1, c=1) * qi(s=-1, n=1) * qi(s=-1, p=1) / (qi(s=1, n=1, c=2) * qi(s=1, p=1, c=2) * qi(s=1, g=-1, c=1))
sig = qi(n=1, c=1) * qi(n=1, g=-1, c=1) * qi(n=1, p=1, c=2) / qi(n=1, p=1, g=-1, c=1) / (qi(s=1, n=1, c=2) * qi(s=-1, n=1, c=1))
Den = qi(s=2, c=1) * qi(s=-1, n=1, c=1)
mons = list(range(-3, 4))
E = [shiftX(FT(X)**i / Den) * rho - FT(X)**i / Den for i in mons]
Ec = FT(1) - sig
D = lcm([e.denominator() for e in E] + [Ec.denominator()])
polys = [RT(e * D) for e in E] + [RT(Ec * D)]
dm = max(pp.degree() for pp in polys)
M = matrix(K1, [[pp[d] for pp in polys[:-1]] for d in range(dm + 1)])
rhs = vector(K1, [-polys[-1][d] for d in range(dm + 1)])
sol = M.solve_right(rhs)
print('kernel', M.right_kernel().dimension())
for c, i in zip(sol, mons):
    print('X^%d :' % i, factor(c) if c != 0 else 0)
save((sol, mons), 'wz_sym.sobj')
