"""
Coloured Jones polynomials from the Kauffman bracket skein theory, by Temperley–Lieb
recoupling (Kauffman–Lins ch. 9): S_n(K) is the n-cable of K with the Jones–Wenzl
idempotent f_n; a crossing of two coloured strands in fusion channel c is the twist
coefficient lambda^{ab}_c; a change of fusion order is a 6j-symbol; a Markov closure is
the sum over the total label j weighted by Delta_j; a plat closure is a cup/cap matrix
element.  No quantum-group R-matrix anywhere: only the bracket relations packaged as
recoupling identities.

Conventions: Kauffman variable A, loop = -A^2 - A^-2, [n] = (A^{2n}-A^{-2n})/(A^2-A^-2),
Delta_n = (-1)^n [n+1] (the n-coloured unknot).  Le's coloured Jones: J_K(n+1) = (-1)^n <S_n(K)>
with K 0-framed, so J_unknot(n) = [n]; his t is our A.
"""
from sage.all import QQ, PolynomialRing, FractionField, LaurentPolynomialRing
from functools import lru_cache

R = FractionField(PolynomialRing(QQ, 'A')); A = R.gen()
LR = LaurentPolynomialRing(QQ, 'A')

@lru_cache(None)
def qint(n):
    n = int(n)
    if n == 0: return R(0)
    return (A ** (2 * n) - A ** (-2 * n)) / (A ** 2 - A ** (-2))
@lru_cache(None)
def qfact(n):
    r = R(1)
    for k in range(1, int(n) + 1): r *= qint(k)
    return r
@lru_cache(None)
def Delta(n):
    return (-1) ** n * qint(n + 1)
def admissible(a, b, c):
    return (a + b + c) % 2 == 0 and abs(a - b) <= c <= a + b
@lru_cache(None)
def theta(a, b, c):
    if not admissible(a, b, c): return R(0)
    m = (a + b - c) // 2; n = (b + c - a) // 2; p = (a + c - b) // 2
    return (-1) ** (m + n + p) * qfact(m + n + p + 1) * qfact(m) * qfact(n) * qfact(p) / (qfact(m + n) * qfact(n + p) * qfact(m + p))
@lru_cache(None)
def tet_kl(a, b, e, c, d, f):
    """Kauffman–Lins Tet[a b e; c d f]: triangles (a,d,e), (b,c,e), (a,b,f), (c,d,f)  (KL 9.10)."""
    for tri in ((a, d, e), (b, c, e), (a, b, f), (c, d, f)):
        if not admissible(*tri): return R(0)
    a_i = [(a + d + e) // 2, (b + c + e) // 2, (a + b + f) // 2, (c + d + f) // 2]
    b_j = [(b + d + e + f) // 2, (a + c + e + f) // 2, (a + b + c + d) // 2]
    m = max(a_i); M = min(b_j)
    I = R(1)
    for bj in b_j:
        for ai in a_i: I *= qfact(bj - ai)
    E = qfact(a) * qfact(b) * qfact(c) * qfact(d) * qfact(e) * qfact(f)
    s = R(0)
    for k in range(m, M + 1):
        term = (-1) ** k * qfact(k + 1)
        for ai in a_i: term /= qfact(k - ai)
        for bj in b_j: term /= qfact(bj - k)
        s += term
    return I / E * s

def tet_tri(t1, t2, t3, t4):
    raise NotImplementedError

@lru_cache(None)
def recouple(a, b, i, c, d, j):
    """The 6j-symbol {a b i; c d j}: the H-network with horizontal edge i joining the vertices
    (a,b,i) and (c,d,i) equals sum_j {a b i; c d j} times the I-network with vertical edge j
    joining (a,d,j) and (b,c,j).  Kauffman–Lins 9.11: Tet * Delta_j / (theta(a,d,j) theta(b,c,j))."""
    if not (admissible(a, b, i) and admissible(c, d, i) and admissible(a, d, j) and admissible(b, c, j)): return R(0)
    # the tetrahedron with triangles (a,b,i), (c,d,i), (a,d,j), (b,c,j) is KL's Tet[a d i; c b j]
    return tet_kl(a, d, i, c, b, j) * Delta(j) / (theta(a, d, j) * theta(b, c, j))

@lru_cache(None)
def twist(a, b, c, sign=1):
    """Half twist of strands a, b in channel c (KL 9.14)."""
    val = (-1) ** ((a + b - c) // 2) * A ** ((c * (c + 2) - a * (a + 2) - b * (b + 2)) // 2)
    return val if sign > 0 else 1 / val

class ColouredBraid(object):
    """m strands, all coloured n.  Basis: fusion trees (c_1, ..., c_{m-1}), c_k = label of the
    fusion of strands 1..k+1 (c_0 = n)."""
    def __init__(self, m, n):
        self.m, self.n = m, n
    def trees(self, total=None):
        n = self.n; out = [[]]
        for k in range(1, self.m):
            new = []
            for t in out:
                prev = t[-1] if t else n
                for c in range(abs(prev - n), prev + n + 1, 2): new.append(t + [c])
            out = new
        res = [tuple(t) for t in out]
        if total is not None:
            res = [t for t in res if (t[-1] if t else n) == total]
        return res
    @lru_cache(None)
    def sigma_matrix(self, x, y, sign):
        """sigma acting on the label c between x (= fusion so far) and y (= fusion after adding
        the next strand), all strands n: entries M[c_old][c_new]."""
        n = self.n
        cs = [c for c in range(abs(x - n), x + n + 1, 2) if admissible(c, n, y)]
        M = {}
        for c_old in cs:
            for c_new in cs:
                s = R(0)
                for e in range(0, 2 * n + 1, 2):
                    if not admissible(x, e, y): continue
                    f1 = recouple(x, n, c_old, n, y, e)       # (x n)->c_old, (c_old n)->y   ==>  (n n)->e, (x e)->y
                    if f1 == 0: continue
                    f2 = recouple(n, n, e, y, x, c_new)       # back: (n n)->e, (x e)->y  ==>  (x n)->c_new, (c_new n)->y
                    s += f1 * twist(n, n, e, sign) * f2
                if s != 0: M[(c_old, c_new)] = s
        return M
    def act(self, vec, k, sign):
        n = self.n
        if k == 1:
            return {t: v * twist(n, n, t[0], sign) for t, v in vec.items()}
        out = {}
        idx = k - 1                                 # label changed: c_{k-1}, at index k-2 in the tuple
        for t, v in vec.items():
            x = t[k - 3] if k >= 3 else n
            y = t[k - 1]
            c_old = t[k - 2]
            M = self.sigma_matrix(x, y, sign)
            for (co, cn), coeff in M.items():
                if co != c_old: continue
                t2 = list(t); t2[k - 2] = cn; t2 = tuple(t2)
                out[t2] = out.get(t2, R(0)) + v * coeff
        return {t: v for t, v in out.items() if v != 0}

def markov_closure(word, m, n):
    """Bracket of the Markov closure of the n-coloured braid (blackboard framing)."""
    cb = ColouredBraid(m, n)
    total = R(0)
    for j in range((m * n) % 2, m * n + 1, 2):
        basis = cb.trees(total=j)
        if not basis: continue
        tr = R(0)
        for t0 in basis:
            vec = {t0: R(1)}
            for letter in word:
                vec = cb.act(vec, abs(letter), 1 if letter > 0 else -1)
            tr += vec.get(t0, R(0))
        total += Delta(j) * tr
    return total

def plat_closure(word, m, n):
    """Bracket of the plat closure (caps on (1,2),(3,4),... top and bottom) of the n-coloured braid on m (even) strands."""
    assert m % 2 == 0
    cb = ColouredBraid(m, n)
    cup = []
    for k in range(1, m):
        cup.append(0 if k % 2 == 1 else n)          # (1,2)->0, then (0,3)->n, (n,4)->0, ...
    cup = tuple(cup)
    vec = {cup: R(1)}
    for letter in word:
        vec = cb.act(vec, abs(letter), 1 if letter > 0 else -1)
    return vec.get(cup, R(0)) * Delta(n) ** (m // 2)

def framing_factor(n, w):
    """Removing w units of blackboard framing from an n-coloured strand: (twist(n,n,0))^{-w}... a kink on an
    n-coloured strand contributes lambda^{nn}_0-type factor (-1)^n A^{n(n+2)} per positive full twist."""
    return ((-1) ** n * A ** (n * (n + 2))) ** (-w)

def coloured_jones_le(word, m, n, closure='markov'):
    """J_K(n) in Le's normalisation from the braid word: J(n) = (-1)^{n-1} <S_{n-1}(K)>_{0-framed}."""
    w = sum(1 if l > 0 else -1 for l in word)
    col = n - 1
    val = markov_closure(word, m, col) if closure == 'markov' else plat_closure(word, m, col)
    return (-1) ** col * val * framing_factor(col, w)

def to_laurent(x):
    x = R(x); num = x.numerator(); den = x.denominator()
    k = 0
    while den(0) == 0:
        den = den // den.parent().gen(); k += 1
    q, r = num.quo_rem(den)
    assert r == 0, "not a Laurent polynomial: %s" % x
    return LR(q) * LR.gen() ** (-k)

if __name__ == '__main__':
    print("Delta:", [Delta(k) for k in range(4)])
    print("closure of empty 1-braid, colour 3 =", markov_closure([], 1, 3) == Delta(3))
    for n in (1, 2, 3):
        v = markov_closure([1], 2, n); ref = Delta(n) * twist(n, n, 0) ** (-1)
        print("  kink test n=%d: closure(sigma_1)/Delta_n = %s ; 1/twist(n,n,0) = %s ; twist = %s" % (n, v / Delta(n), 1 / twist(n, n, 0), twist(n, n, 0)))
    # trefoil = closure of sigma_1^3, and figure-eight = closure of sigma_1 sigma_2^-1 sigma_1 sigma_2^-1
    for name, word, m in (('3_1', [1, 1, 1], 2), ('4_1', [1, -2, 1, -2], 3)):
        for n in (1, 2, 3):
            print(name, "J(%d) =" % n, to_laurent(coloured_jones_le(word, m, n)))
