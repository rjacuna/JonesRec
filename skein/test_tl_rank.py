"""The tensor model of the Temperley-Lieb category is faithful on non-crossing matchings: a numeric regression.

Lean proves (TL/Faithful.lean: bijective, tensorIso; lead labels in TL/Match/Lead.lean) that the canonical functor from the diagram category matchCat delta to the tensor
model tensorCat A (delta = -(A^2 + A^-2)) is bijective on every Hom, for every A != 0, over every field: nothing
generic is assumed, delta = 0 and roots of unity included.  This test checks the same statement by exact arithmetic
in prime fields F_p, where A of any multiplicative order r | p - 1 is exact, so the non-generic points are hit exactly.

Conventions are those of lean/JonesRec/TL/Tensor/Basic.lean: n strands = bit strings x[0..n-1] (strand 0 leftmost),
a map n -> m is a 2^m x 2^n matrix (rows = target), the cup U = [[0, A], [-A^-1, 0]] and the cap C = U^-1 =
[[0, -A], [A^-1, 0]]; cupP n i / capP n i put them on strands i, i + 1.  Boundary points of a diagram n -> m are
numbered as TL/Match/NC.lean's pos: bottom j -> j, top j -> n + m - 1 - j.

  words      every non-crossing matching n -> m (n + m <= 8) is built as a positional word (caps on the bottom, then
             cups on the top) and its image is the matrix product of the Lean generators cupP / capP; it equals the
             arc-product state sum (cup U, cap C, through strand [x = y]); random cup/cap words (closed loops
             included) equal delta^loops times the state sum of the diagram they reduce to
  rank       for every (n, m) with n + m <= 8 the images of the Catalan(N/2) non-crossing matchings are linearly
             independent: rank = Catalan.  At A of every multiplicative order 1..24, 30, 40, 48 (delta = 0 at order 8,
             delta = 1 at 3 and 6, delta = -1 at 12, delta = +-sqrt 2 at 16, delta = +-2 at 1, 2, 4, and [k] = 0 for
             the k with 4k divisible by the order), in characteristic 2, 3 and 5, and at two generic points
  leading    the triangularity behind the Lean proof (leadL, leadL_inj): distinct matchings have distinct lead labels,
             every nonzero entry of an image has a bent label opposite on the arcs and at least the lead in
             lexicographic order (Lean orders by key, the sum of the positions labelled 0; both orders work), and the
             lead entry is nonzero
  closure    for n = m <= 4 the closure of the image, the quantum trace sum_f w(f) x[f, f] with the pivotal weight
             d = (-A^2, -A^-2) of TL/Tensor/Trace.lean, is delta^ncl, where ncl is the number of loops of the closure
             of the diagram (TL/Match/Part.lean), counted here independently by following arcs

    sage -python skein/test_tl_rank.py
"""
import sys, random
from math import comb
import numpy as np

fails = []


def check(name, ok, detail=''):
    print('  %-66s %s%s' % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)
    if not ok:
        fails.append(name)


# ---------------------------------------------------------------- arithmetic in F_p
def inv(a, p):
    return pow(a % p, p - 2, p)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def mult_order(a, p):
    k, x = 1, a % p
    while x != 1:
        x = x * a % p
        k += 1
    return k


def element_of_order(r, p):
    for g in range(2, p):
        if mult_order(g, p) == p - 1:
            return pow(g, (p - 1) // r, p)
    return 1   # p = 2


def rank_mod_p(rows, p):
    M = np.array(rows, dtype=np.int64) % p
    R, Cn = M.shape
    r = 0
    for c in range(Cn):
        piv = next((i for i in range(r, R) if M[i, c]), None)
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = M[r] * inv(int(M[r, c]), p) % p
        for i in np.nonzero(M[:, c])[0]:
            if i != r:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == R:
            break
    return r


def delta_of(A, p):
    Ai = inv(A, p)
    return (-(A * A + Ai * Ai)) % p


# ---------------------------------------------------------------- the Lean generators
def bits(i, n):
    return [(i >> (n - 1 - j)) & 1 for j in range(n)]


def index(b):
    return int(''.join(map(str, b)) or '0', 2)


def U(A, p):
    return {(0, 1): A % p, (1, 0): (-inv(A, p)) % p}


def C(A, p):
    return {(0, 1): (-A) % p, (1, 0): inv(A, p)}


def cupP(n, i, A, p):
    """n -> n + 2, U on strands i, i + 1 of the target."""
    u = U(A, p)
    M = np.zeros((2 ** (n + 2), 2 ** n), dtype=np.int64)
    for yi in range(2 ** (n + 2)):
        y = bits(yi, n + 2)
        w = u.get((y[i], y[i + 1]), 0)
        if w:
            M[yi, index(y[:i] + y[i + 2:])] = w
    return M


def capP(n, i, A, p):
    """n + 2 -> n, C on strands i, i + 1 of the source."""
    c = C(A, p)
    M = np.zeros((2 ** n, 2 ** (n + 2)), dtype=np.int64)
    for xi in range(2 ** (n + 2)):
        x = bits(xi, n + 2)
        w = c.get((x[i], x[i + 1]), 0)
        if w:
            M[index(x[:i] + x[i + 2:]), xi] = w
    return M


# ---------------------------------------------------------------- non-crossing matchings in pos numbering
def catalan(k):
    return comb(2 * k, k) // (k + 1)


def nc_matchings(N):
    """All non-crossing perfect matchings of 0..N-1 as partner lists."""
    if N == 0:
        return [[]]
    out = []
    for k in range(1, N, 2):
        for L in nc_matchings(k - 1):
            for R in nc_matchings(N - k - 1):
                s = [0] * N
                s[0], s[k] = k, 0
                for a, b in enumerate(L):
                    s[a + 1] = b + 1
                for a, b in enumerate(R):
                    s[a + k + 1] = b + k + 1
                out.append(s)
    return out


def pt(n, m, q):
    return ('b', q) if q < n else ('t', n + m - 1 - q)


def statesum(sig, n, m, A, p):
    """The arc-product formula: cup U(y_j, y_j'), cap C(x_j, x_j'), through strand [x_j = y_j']."""
    u, c = U(A, p), C(A, p)
    arcs = [(pt(n, m, q), pt(n, m, sig[q])) for q in range(n + m) if q < sig[q]]
    M = np.zeros((2 ** m, 2 ** n), dtype=np.int64)
    for yi in range(2 ** m):
        y = bits(yi, m)
        for xi in range(2 ** n):
            x = bits(xi, n)
            w = 1
            for (s1, j1), (s2, j2) in arcs:
                if s1 == 'b' and s2 == 'b':
                    w = w * c.get((x[j1], x[j2]), 0) % p        # j1 < j2
                elif s1 == 't' and s2 == 't':
                    w = w * u.get((y[j2], y[j1]), 0) % p        # tops are numbered right to left: j2 < j1
                else:
                    w = w * (x[j1] == y[j2])
                if w == 0:
                    break
            M[yi, xi] = w
    return M


def word_of(sig, n, m):
    """A positional word for the matching: a list of ('cap', k, i) (k + 2 -> k) then ('cup', k, i) (k -> k + 2).

    The bottom row is reduced by capping adjacent matched bottom points; what is left are the through strands, in
    order; the top row is reduced the same way and its cups are applied in reverse."""
    partner = {}
    for q in range(n + m):
        partner[pt(n, m, q)] = pt(n, m, sig[q])
    word = []
    bot = [('b', j) for j in range(n)]
    while True:
        i = next((i for i in range(len(bot) - 1) if partner[bot[i]] == bot[i + 1]), None)
        if i is None:
            break
        word.append(('cap', len(bot) - 2, i))
        bot = bot[:i] + bot[i + 2:]
    top = [('t', j) for j in range(m)]
    cups = []
    while True:
        i = next((i for i in range(len(top) - 1) if partner[top[i]] == top[i + 1]), None)
        if i is None:
            break
        cups.append(('cup', len(top) - 2, i))
        top = top[:i] + top[i + 2:]
    assert len(bot) == len(top) and all(partner[b] == t for b, t in zip(bot, top)), 'not non-crossing'
    return word + cups[::-1]


def image(sig, n, m, A, p):
    """The image of the matching in the tensor model: the product of the generator matrices of its word."""
    M = np.eye(2 ** n, dtype=np.int64)
    for kind, k, i in word_of(sig, n, m):
        M = (cupP(k, i, A, p) if kind == 'cup' else capP(k, i, A, p)) @ M % p
    return M


# ---------------------------------------------------------------- the test points
def points():
    primes = [q for q in range(5, 3000) if is_prime(q)]
    out = []
    for r in list(range(1, 25)) + [30, 40, 48]:
        p = next(q for q in primes if (q - 1) % r == 0)
        out.append((p, element_of_order(r, p), 'ord A = %d' % r))
    out += [(2, 1, 'char 2, A = 1'), (3, 1, 'char 3, A = 1'), (3, 2, 'char 3, A = -1'),
            (5, 2, 'char 5, A^2 = -1'), (1000003, 2, 'generic, p = 1000003'), (1000003, 123457, 'generic, p = 1000003')]
    return out


def describe(p, A):
    d = delta_of(A, p)
    q2 = A ** 4 % p                         # [k] = 0 iff q^{2k} = 1 with q = A^2, q^2 != 1
    zeros = [k for k in range(2, 13) if q2 != 1 and pow(q2, k, p) == 1]
    ds = d if d <= p // 2 else d - p
    if p > 5 and d * d % p == 2:
        ds = '+-sqrt2'
    return 'delta=%s%s' % (ds, (' [k]=0 for k in %s' % zeros) if zeros else '')


# ---------------------------------------------------------------- the checks
def test_words():
    for (p, A) in [(10007, 2), (17, element_of_order(8, 17)), (97, element_of_order(16, 97)),
                   (7, element_of_order(3, 7)), (13, element_of_order(12, 13)), (2, 1), (3, 2)]:
        ok = True
        for N in range(0, 9, 2):
            for n in range(N + 1):
                for sig in nc_matchings(N):
                    if not np.array_equal(image(sig, n, N - n, A, p), statesum(sig, n, N - n, A, p) % p):
                        ok = False
        check('word image == state sum, n + m <= 8, p=%d A=%d' % (p, A), ok)
    # random words with closed loops: product == delta^loops * statesum(reduced diagram)
    rng = random.Random(1)
    for (p, A) in [(10007, 2), (17, element_of_order(8, 17)), (2, 1)]:
        delta = delta_of(A, p)
        ok = True
        for _ in range(200):
            n = rng.randint(0, 4)
            D = {('b', j): ('t', j) for j in range(n)}
            D.update({('t', j): ('b', j) for j in range(n)})
            m, M, coeff = n, np.eye(2 ** n, dtype=np.int64), 1
            for _ in range(rng.randint(0, 10)):
                if (rng.random() < 0.5 or m < 2) and m + 2 <= 8:
                    i = rng.randint(0, m)
                    M = cupP(m, i, A, p) @ M % p
                    sh = lambda q: q if q[0] == 'b' or q[1] < i else ('t', q[1] + 2)
                    D = {sh(a): sh(b) for a, b in D.items()}
                    D[('t', i)], D[('t', i + 1)] = ('t', i + 1), ('t', i)
                    m += 2
                elif m >= 2:
                    i = rng.randint(0, m - 2)
                    M = capP(m - 2, i, A, p) @ M % p
                    t0, t1 = ('t', i), ('t', i + 1)
                    if D[t0] == t1:
                        coeff = coeff * delta % p
                        D = {a: b for a, b in D.items() if a not in (t0, t1)}
                    else:
                        a0, a1 = D.pop(t0), D.pop(t1)
                        D[a0], D[a1] = a1, a0
                    sh = lambda q: q if q[0] == 'b' or q[1] < i else ('t', q[1] - 2)
                    D = {sh(a): sh(b) for a, b in D.items()}
                    m -= 2
            posn = lambda q: q[1] if q[0] == 'b' else n + m - 1 - q[1]
            sig = [0] * (n + m)
            for a, b in D.items():
                sig[posn(a)] = posn(b)
            if not np.array_equal(M % p, coeff * statesum(sig, n, m, A, p) % p):
                ok = False
        check('random cup/cap words == delta^loops * state sum, p=%d A=%d' % (p, A), ok)


def test_rank(pts):
    for (p, A, label) in pts:
        bad = []
        for N in range(0, 9, 2):
            sigs = nc_matchings(N)
            for n in range(N + 1):
                r = rank_mod_p([image(s, n, N - n, A, p).flatten() for s in sigs], p)
                if r != catalan(N // 2):
                    bad.append((n, N - n, r, catalan(N // 2)))
        check('rank = Catalan, n + m <= 8, p=%d A=%d (%s; %s)' % (p, A, label, describe(p, A)), not bad, str(bad) if bad else '')


def lead(sig):
    return tuple(0 if q < sig[q] else 1 for q in range(len(sig)))


def bent_label(xi, yi, n, m):
    x, y = bits(xi, n), bits(yi, m)
    return tuple(x + [1 - y[m - 1 - k] for k in range(m)])   # pos n + k is top m - 1 - k


def test_leading(pts):
    for (p, A, label) in pts:
        ok = True
        for N in range(0, 9, 2):
            sigs = nc_matchings(N)
            leads = [lead(s) for s in sigs]
            ok &= len(set(leads)) == len(leads)
            for n in range(N + 1):
                m = N - n
                for s, L in zip(sigs, leads):
                    M = image(s, n, m, A, p)
                    for yi, xi in zip(*np.nonzero(M)):
                        lab = bent_label(xi, yi, n, m)
                        ok &= all(lab[q] != lab[s[q]] for q in range(N)) and lab >= L
                    Ly = index([1 - L[n + (m - 1 - j)] for j in range(m)])
                    ok &= M[Ly, index(list(L[:n]))] % p != 0
        check('lead labels injective, support >= lead, lead entry != 0: p=%d A=%d' % (p, A), bool(ok))


def ncl(sig, n):
    """Loops of the closure of a matching n -> n: join top j to bottom j, count the components."""
    N, seen, loops = 2 * n, [False] * (2 * n), 0
    closer = lambda q: 2 * n - 1 - q     # bottom j = pos j  <->  top j = pos 2n - 1 - j
    for s in range(N):
        if seen[s]:
            continue
        loops += 1
        q = s
        while not seen[q]:
            seen[q] = seen[sig[q]] = True
            q = closer(sig[q])
    return loops


def qtr(M, n, A, p):
    d = [(-A * A) % p, (-inv(A, p) ** 2) % p]
    t = 0
    for f in range(2 ** n):
        w = 1
        for b in bits(f, n):
            w = w * d[b] % p
        t = (t + w * int(M[f, f])) % p
    return t


def test_closure(pts):
    for (p, A, label) in pts:
        delta = delta_of(A, p)
        ok = True
        for n in range(5):
            for sig in nc_matchings(2 * n):
                ok &= qtr(image(sig, n, n, A, p), n, A, p) == pow(delta, ncl(sig, n), p)
        check('closure = delta^ncl, n = m <= 4, p=%d A=%d (%s)' % (p, A, describe(p, A)), bool(ok))
    # the loop counter itself: identity has n loops, e_1 closes to n - 1, the rainbow cap-cup on 2 strands to 1
    ok = (ncl([3, 2, 1, 0], 2) == 2 and ncl([1, 0, 3, 2], 2) == 1 and ncl([], 0) == 0
          and ncl([5, 4, 3, 2, 1, 0], 3) == 3)
    check('ncl: identity n loops, e_1 on 2 strands one loop', ok)


if __name__ == '__main__':
    pts = points()
    print('words:'); test_words()
    print('rank:'); test_rank(pts)
    print('leading:'); test_leading([pts[i] for i in (0, 2, 5, 7, 11, 15)] + pts[-6:])
    print('closure:'); test_closure(pts)
    print('\n%s' % ('all TL rank checks pass' if not fails else 'FAILED: ' + ', '.join(fails)))
    sys.exit(1 if fails else 0)
