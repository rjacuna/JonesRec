"""Does the engine satisfy the identities that DEFINE the calculus it claims to implement?

Comparing a few colours against another program checks agreement on those colours.  These checks are stronger: each is
an identity that holds for the Kauffman-Lins recoupling calculus and fails for almost any perturbation of a coefficient,
a normalisation or a sign.  Together they pin the implementation to the Reshetikhin-Turaev invariant of the closure:

  loop values      Delta_n = (-1)^n [n+1], and [n] the quantum integer in A
  theta            symmetric in its three labels, theta(a, b, 0) = delta_ab Delta_a
  recoupling       the 6j change of basis is inverted by itself with the theta / Delta weights that the braid
                   generator uses -- this is the identity sigma_2 is built on, so it pins both at once
  braid relations  rho(s1) rho(s2) rho(s1) = rho(s2) rho(s1) rho(s2) and rho(s) rho(s)^-1 = 1 in every colour and
                   every total label: the generators really do represent the braid group
  twist            the two signs are inverse, so the framing factor is a unit
  Markov moves     the closure is unchanged by conjugation, and stabilisation multiplies it by exactly the framing
                   factor the writhe normalisation divides out -- which is why the answer is a link invariant
  unknot           normalises to 1 in every colour

    sage -python skein/test_identities.py [colours...]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'aj'))
import numpy as np
import modjones as mj
from qholo import kauffman_points, PRIMES

p = PRIMES[0]; K = 12
ap = kauffman_points(p, K, 400, seed=11); mp = mj.ModPoints(p, ap)
colours = [int(x) for x in sys.argv[1:]] or [1, 2, 3, 5]
ok_all = True
def report(name, ok, detail=''):
    global ok_all; ok_all &= bool(ok)
    print("  %-58s %s%s" % (name, 'ok' if ok else 'FAILED', (' ' + detail) if detail else ''), flush=True)

print("engine identities at %d points of GF(%d), colours %s" % (K, p, colours))

# ---- loop values and quantum integers
one = np.ones(K, dtype=np.int64)
report("[1] = 1", np.array_equal(mp.qint(1), one))
report("[2] = A^2 + A^-2", np.array_equal(mp.qint(2), mp.add(mp.apow(2), mp.apow(-2))))
ok = all(np.array_equal(mp.Delta(n), (mp.qint(n + 1) if n % 2 == 0 else mp.neg(mp.qint(n + 1)))) for n in range(0, 12))
report("Delta_n = (-1)^n [n+1] for n <= 11", ok)

# ---- theta
ok = True
for (a, b, c) in [(2, 2, 0), (2, 4, 2), (4, 4, 4), (6, 4, 2), (6, 6, 8)]:
    if not mj.adm(a, b, c): continue
    vals = [mp.theta(x, y, z) for (x, y, z) in ((a, b, c), (b, a, c), (a, c, b), (c, b, a), (b, c, a), (c, a, b))]
    ok &= all(np.array_equal(vals[0], v) for v in vals[1:])
report("theta symmetric in its three labels", ok)
ok = all(np.array_equal(mp.theta(a, a, 0), mp.Delta(a)) for a in (0, 2, 4, 6))
report("theta(a, a, 0) = Delta_a", ok)

# ---- the recoupling change of basis is inverted with the weights the braid generator uses
for n in colours:
    bad = 0
    for (x, z) in [(n, n), (n, 3 * n if (3 * n) % 2 == n % 2 else 3 * n - 1), (max(0, n - 1) + (n % 2), n)]:
        ys, es, F = mj.sixj_family(mp, x, z, n)
        if not ys or not es: continue
        w = np.stack([mp.mul(mp.mul(mp.theta(x, e, z), mp.theta(n, n, e)), mp.Delta_inv(e)) for e in es])
        D = np.stack([mp.mul(mp.Delta(y), mp.inv(mp.mul(mp.theta(x, n, y), mp.theta(y, n, z)))) for y in ys])
        # sum_y  F[y, e] w(e) F[y, e'] D(y)  =  delta(e, e')   (through the exact modular product, not a raw sum,
        # which would overflow int64 on residues this size)
        X = np.ascontiguousarray((F * w[None, :, :] % p).transpose(2, 1, 0))      # (K, e, y)
        Y = np.ascontiguousarray((F * D[:, None, :] % p).transpose(2, 0, 1))      # (K, y, e')
        M = mj.matmul_mod(p, X, Y)                                                # (K, e, e')
        I = np.broadcast_to(np.eye(len(es), dtype=np.int64), M.shape)
        bad += int(np.count_nonzero(M != I))
    report("colour %d: 6j inverse relation (the one sigma_2 is built on)" % n, bad == 0, '' if bad == 0 else '%d entries wrong' % bad)

# ---- twist coefficients are units, and the two signs are inverse
ok = True
for n in colours:
    for c in range(0, 2 * n + 1, 2):
        if mj.adm(n, n, c): ok &= np.array_equal(mp.mul(mp.twist(n, n, c, 1), mp.twist(n, n, c, -1)), one)
report("twist(+) * twist(-) = 1", ok)

# ---- the generators represent the braid group
for n in colours:
    bad = 0; tested = 0
    for j in range((3 * n) % 2, 3 * n + 1, 2):
        rep = mj.BraidRep(mp, n, j)
        if rep.B == 0: continue
        tested += 1
        A1 = mj.host(rep.act_word(None, [1, 2, 1])); A2 = mj.host(rep.act_word(None, [2, 1, 2]))
        bad += int(not np.array_equal(A1, A2))
        for g in (1, 2):
            bad += int(not np.array_equal(mj.host(rep.act_word(None, [g, -g])), mj.host(rep.act_word(None, []))
                       if rep.act_word(None, []) is not None else np.broadcast_to(np.eye(rep.B, dtype=np.int64), (K, rep.B, rep.B))))
    report("colour %d: braid relations in all %d total labels" % (n, tested), bad == 0, '' if not bad else '%d failures' % bad)

# ---- Markov moves on the closure
for n in colours:
    beta = [1, 1, -2, 1, -2]                      # a 3-braid
    gamma = [2, -1]
    conj = gamma + beta + [-g for g in reversed(gamma)]
    a = mj.markov_closure_mod(mp, beta, 3, n); b = mj.markov_closure_mod(mp, conj, 3, n)
    report("colour %d: closure invariant under conjugation" % n, np.array_equal(a, b))
    # stabilisation: a 2-braid closed on 3 strands with one extra crossing, against the same braid closed on 2
    beta2 = [1, 1, 1]
    for s in (1, -1):
        c2 = mj.markov_closure_mod(mp, beta2, 2, n)
        c3 = mj.markov_closure_mod(mp, beta2 + [s * 2], 3, n)
        # the extra crossing contributes exactly the framing factor  (-1)^n A^{s (n^2 + 2n)}
        fac = mp.apow(s * (n * n + 2 * n))
        if n % 2: fac = mp.neg(fac)
        report("colour %d: stabilisation by sigma^%+d is the framing factor" % (n, s), np.array_equal(c3, mp.mul(c2, fac)))

# ---- the unknot
for n in colours:
    v = mj.markov_closure_mod(mp, [], 1, n)
    report("colour %d: unknot closure = Delta_n, so J = 1 after normalising" % n, np.array_equal(v, mp.Delta(n)))

# ---- the plat routes, against the braid route on knots presented both ways
#      (the identities above are Markov moves, which say nothing about a plat closure; these knots are two-bridge AND
#      of braid index 3, so the two closures must agree -- up to the mirror, since the two presentations need not
#      describe the same chirality, and a mirror is q -> 1/q, i.e. the same values read at the inverse points)
from sage.all import ZZ
from sage.knots.knotinfo import KnotInfo
NMAXP = 7
qinv = mj.inv_vec(ap, p)
for knot, (pq, braid) in {'4_1': ((5, 2), None), '5_2': ((7, 3), None), '6_2': ((11, 3), None), '6_3': ((13, 5), None)}.items():
    w4 = mj.plat_word(mj.cont_frac_odd(*pq))
    br = [int(x) for x in getattr(KnotInfo, 'K' + knot).braid_notation()]
    Jp = mj.jones_at_points(w4, 4, 'plat', p, ap, NMAXP)
    Jm = mj.jones_at_points(br, 3, 'markov', p, ap, NMAXP)
    Jmi = mj.jones_at_points(br, 3, 'markov', p, qinv, NMAXP)
    same = np.array_equal(Jp, Jm); mirror = np.array_equal(Jp, Jmi)
    report("%s: 4-plat closure == 3-braid closure for N <= %d%s" % (knot, NMAXP, ' (mirror)' if mirror and not same else ''), same or mirror)

# ---- the production trace path against its reference
#      trace_word skips the final product and carries diagonals as vectors instead of matrices, so a sidedness slip
#      would change answers for some word shapes and not others.  act_word is the straightforward version and is now
#      called from nowhere else, so without this the two can drift apart silently.
_words = [[], [1], [2], [1, 1, 1], [2, 2], [1, 2], [2, 1], [-1, 2, 2, 2, -1, 2, 2, 2],
          [2, -1, 2], [1, -1], [-2, -2, 1], [1, 2, 1, 2]]
_bad = []
for _n in range(0, min(max(colours), 6) + 1):
    _mp = mj.ModPoints(p, ap); _mp.qftab_L = 3 * _n + 4; mj.qfact_tables(_mp, _mp.qftab_L)
    for _j in range((3 * _n) % 2, 3 * _n + 1, 2):
        _rep = mj.BraidRep(_mp, _n, _j)
        if _rep.B == 0: continue
        for _w in _words:
            _R = _rep.act_word(None, _w)
            _want = _mp.scal(_rep.B) if _R is None else mj.host(mj.trace_dev(_R, p))
            _got = mj.host(_rep.trace_word(_w))
            if not np.array_equal(np.asarray(_want) % p, np.asarray(_got) % p): _bad.append((_n, _j, tuple(_w)))
report("trace_word == act_word for %d words, colours 0..%d" % (len(_words), min(max(colours), 6)),
       not _bad, '' if not _bad else str(_bad[:3]))

print("\nall identities hold" if ok_all else "\nSOME IDENTITIES FAILED")
sys.exit(0 if ok_all else 1)
