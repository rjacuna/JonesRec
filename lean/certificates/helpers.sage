load('sixj.sage')
Pv.<w> = PolynomialRing(QQ)
def show(f):
    f = R(f)
    if f == 0: return '0'
    numr, denr = Pv(f.numerator()(w)), Pv(f.denominator()(w))
    mult = {}
    for fac, e in numr.factor(): mult[fac] = mult.get(fac, 0) + e
    for fac, e in denr.factor(): mult[fac] = mult.get(fac, 0) - e
    cyc = {}; other = {}
    for fac, e in mult.items():
        if fac == w: continue
        for d in range(1, 300):
            if fac == cyclotomic_polynomial(d, 'w'): cyc[d] = cyc.get(d, 0) + e; break
        else: other[fac] = e
    ek = {}
    for d in range(max(list(cyc) + [3]), 2, -1):
        m = cyc.get(d, 0) - sum(e for k, e in ek.items() if (2 * k) % d == 0)
        if m != 0:
            k = d if d % 2 else d // 2
            ek[k] = ek.get(k, 0) + m
    parts = ['[%d]^%d' % (k, e) if e != 1 else '[%d]' % k for k, e in sorted(ek.items()) if e != 0]
    return '%s(v-1/v)^%d %s%s' % ('-' if numr.leading_coefficient() * denr.leading_coefficient() < 0 else '', cyc.get(1, 0), ' '.join(parts), (' OTHER ' + str(other)) if other else '')
