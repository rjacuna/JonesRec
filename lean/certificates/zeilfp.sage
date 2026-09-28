# Numeric exploration over GF(P0): everything numeric except T = v^k.
P0 = 1000003
Fp = GF(P0)
vv = Fp(123457)
RT.<T> = PolynomialRing(Fp); FT = RT.fraction_field()
def run(n, p, a, b, verbose=True):
    def V(k=0, c=0): return FT(T)**k * FT(vv)**c
    def qk(k, c):      # [k*k + c] with k in {-1,0,1}
        x = V(k, c); return (x - 1/x) / (vv - 1/vv)
    def q(m): return (vv**m - vv**(-m)) / (vv - 1/vv)
    A1, A2, A3, A4 = n + a, p + a, p + b, n + b
    B1, B2, B3 = p + a + b, n + a + b, n + p
    rho = -qk(1, 2) * qk(-1, B1) * qk(-1, B2) * qk(-1, B3) / (qk(1, 1 - A1) * qk(1, 1 - A2) * qk(1, 1 - A3) * qk(1, 1 - A4))
    rp = qk(1, -A1) * qk(1, -A2) / (qk(-1, B1 + 1) * qk(-1, B2 + 1))
    rm = qk(-1, B1) * qk(-1, B2) / (qk(1, 1 - A1) * qk(1, 1 - A2))
    x = vv**(2*b + 1) + vv**(-(2*b + 1))
    al = (vv - 1/vv)**2 * q(a + 1)**2 * q(a + 1 + p - n) * q(a + 1 + n - p) / (q(2*a + 1) * q(2*a + 2))
    ga = (vv - 1/vv)**2 * q(n + a + 1) * q(p + a + 1) * q(n - a + 1) * q(p - a + 1) / (q(2*a) * q(2*a + 1))
    def shiftT(f): return FT(f.numerator()(vv*T)) / FT(f.denominator()(vv*T))
    dens = {
      '1': FT(1),
      'Bp': qk(-1, B1 + 1) * qk(-1, B2 + 1),
      'Ap': qk(1, 1 - A1) * qk(1, 1 - A2),
      'A': qk(1, -A1) * qk(1, -A2),
      'BpAp': qk(-1, B1 + 1) * qk(-1, B2 + 1) * qk(1, 1 - A1) * qk(1, 1 - A2),
      'BpA': qk(-1, B1 + 1) * qk(-1, B2 + 1) * qk(1, -A1) * qk(1, -A2),
    }
    res = {}
    for name, Den in dens.items():
        for deg in range(1, 13):
            mons = list(range(-deg, deg + 1))
            E = [FT(1)] + [shiftT(FT(T)**i / Den) * rho - FT(T)**i / Den for i in mons]
            Ec = al * rp + ga * rm - x
            D = lcm([e.denominator() for e in E] + [Ec.denominator()])
            polys = [RT(e * D) for e in E] + [RT(Ec * D)]
            dmax = max(pp.degree() for pp in polys)
            M = matrix(Fp, [[pp[dd] for pp in polys[:-1]] for dd in range(dmax + 1)])
            rhs = vector(Fp, [-polys[-1][dd] for dd in range(dmax + 1)])
            try:
                sol = M.solve_right(rhs)
            except ValueError:
                continue
            res[name] = (deg, sol, mons)
            if verbose: print('  %s: solvable at numerator degree +-%d, kernel dim %d' % (name, deg, M.right_kernel().dimension()))
            break
        else:
            if verbose: print('  %s: none up to +-12' % name)
    return res
for (n, p, a, b) in [(11, 9, 5, 4), (13, 10, 6, 7)]:
    print('n=%d p=%d a=%d b=%d' % (n, p, a, b))
    run(n, p, a, b)
