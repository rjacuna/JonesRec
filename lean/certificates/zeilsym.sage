# Symbolic certificate with the known shape: R = sum_{i=-4..4} c_i T^i / ([B1+1-k][B2+1-k]).
B1r.<v, N, P, Va, Vb> = PolynomialRing(QQ)
K1 = B1r.fraction_field()
RT.<T> = PolynomialRing(K1); FT = RT.fraction_field()
vv = K1(v)
def Vp(k=0, n=0, p=0, a=0, b=0, c=0):
    return FT(T)**k * K1(N)**n * K1(P)**p * K1(Va)**a * K1(Vb)**b * vv**c
def qi(**kw):
    x = Vp(**kw); return (x - 1/x) / (vv - 1/vv)
def shiftT(f): return FT(f.numerator()(vv*T)) / FT(f.denominator()(vv*T))
rho = -qi(k=1, c=2) * qi(k=-1, p=1, a=1, b=1) * qi(k=-1, n=1, a=1, b=1) * qi(k=-1, n=1, p=1) / (
      qi(k=1, n=-1, a=-1, c=1) * qi(k=1, p=-1, a=-1, c=1) * qi(k=1, p=-1, b=-1, c=1) * qi(k=1, n=-1, b=-1, c=1))
rp = qi(k=1, n=-1, a=-1) * qi(k=1, p=-1, a=-1) / (qi(k=-1, p=1, a=1, b=1, c=1) * qi(k=-1, n=1, a=1, b=1, c=1))
rm = qi(k=-1, p=1, a=1, b=1) * qi(k=-1, n=1, a=1, b=1) / (qi(k=1, n=-1, a=-1, c=1) * qi(k=1, p=-1, a=-1, c=1))
x = Vp(b=2, c=1) + 1/Vp(b=2, c=1)
d2 = (vv - 1/vv)**2
al = d2 * qi(a=1, c=1)**2 * qi(a=1, p=1, n=-1, c=1) * qi(a=1, n=1, p=-1, c=1) / (qi(a=2, c=1) * qi(a=2, c=2))
ga = d2 * qi(n=1, a=1, c=1) * qi(p=1, a=1, c=1) * qi(n=1, a=-1, c=1) * qi(p=1, a=-1, c=1) / (qi(a=2) * qi(a=2, c=1))
Den = qi(k=-1, p=1, a=1, b=1, c=1) * qi(k=-1, n=1, a=1, b=1, c=1)
mons = list(range(-4, 5))
E = [FT(1)] + [shiftT(FT(T)**i / Den) * rho - FT(T)**i / Den for i in mons]
Ec = al * rp + ga * rm - x
D = lcm([e.denominator() for e in E] + [Ec.denominator()])
polys = [RT(e * D) for e in E] + [RT(Ec * D)]
dmax = max(pp.degree() for pp in polys)
print('unknowns', len(E), 'equations', dmax + 1, flush=True)
M = matrix(K1, [[pp[dd] for pp in polys[:-1]] for dd in range(dmax + 1)])
rhs = vector(K1, [-polys[-1][dd] for dd in range(dmax + 1)])
sol = M.solve_right(rhs)
print('kernel dim', M.right_kernel().dimension())
be = sol[0]
print('beta depends on Vb:', be.numerator().degree(Vb) > 0 or be.denominator().degree(Vb) > 0)
print('beta =', factor(be))
for c, i in zip(sol[1:], mons):
    print('c_%d =' % i, factor(c) if c != 0 else 0)
save((sol, mons), 'cert_sym.sobj')
