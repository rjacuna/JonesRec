P0 = 1000003; Fp = GF(P0); vv = Fp(123457)
RT.<X> = PolynomialRing(Fp); FT = RT.fraction_field()
def q(m): return (vv**m - vv**(-m)) / (vv - 1/vv)
def qx(c, s=1):
    x = FT(X)**s * vv**c; return (x - 1/x) / (vv - 1/vv)
def shiftX(f): return FT(f.numerator()(vv*X)) / FT(f.denominator()(vv*X))
def run(n, p, g):
    rho = qx(3, 2) / qx(1, 2) * qx(g + 1) * qx(n, -1) * qx(p, -1) / (qx(n + 2) * qx(p + 2) * qx(1 - g))
    sig = q(n + 1) * q(n + 1 - g) * q(n + p + 2) / q(n + p + 1 - g) / (qx(n + 2) * qx(n + 1, -1))
    w2 = qx(1, 2)
    dens = {'[2b+1]': w2, '[2b+1][n+1-b]': w2 * qx(n + 1, -1), '[2b+1][n+b+2]': w2 * qx(n + 2),
            '[2b+1][n+1-b][n+b+2]': w2 * qx(n + 1, -1) * qx(n + 2), '[2b+1][b-g]': w2 * qx(-g),
            '[2b+1][b-g][n+1-b]': w2 * qx(-g) * qx(n + 1, -1), '[2b-1]': qx(-1, 2), '[2b-1][n+1-b]': qx(-1, 2) * qx(n + 1, -1)}
    for name, Den in dens.items():
        for deg in range(0, 8):
            mons = list(range(-deg, deg + 1))
            E = [shiftX(FT(X)**i / Den) * rho - FT(X)**i / Den for i in mons]
            Ec = FT(1) - sig
            D = lcm([e.denominator() for e in E] + [Ec.denominator()])
            polys = [RT(e * D) for e in E] + [RT(Ec * D)]
            dm = max(pp.degree() for pp in polys)
            Mx = matrix(Fp, [[pp[d] for pp in polys[:-1]] for d in range(dm + 1)])
            rhs = vector(Fp, [-polys[-1][d] for d in range(dm + 1)])
            try: sol = Mx.solve_right(rhs)
            except ValueError: continue
            print('  n=%d p=%d g=%d  %s: numerator degree +-%d, kernel %d' % (n, p, g, name, deg, Mx.right_kernel().dimension()))
            break
        else:
            print('  n=%d p=%d g=%d  %s: none' % (n, p, g, name))
for (n, p, g) in [(9, 7, 2), (11, 8, 3)]:
    run(n, p, g)
