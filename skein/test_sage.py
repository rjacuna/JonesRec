from recoupling import *
from sage.all import Knot, BraidGroup, LaurentPolynomialRing, QQ, var
B2 = BraidGroup(2); B3 = BraidGroup(3)
knots = {'3_1': (Knot(B2([1, 1, 1])), [1, 1, 1], 2), '4_1': (Knot(B3([1, -2, 1, -2])), [1, -2, 1, -2], 3)}
for name, (K, word, m) in knots.items():
    for N in (2, 3, 4):
        ref = K.colored_jones_polynomial(N)
        ours = to_laurent(coloured_jones_le(word, m, N))
        print("%s N=%d  sage: %s" % (name, N, ref))
        print("       ours: %s" % ours)
        # try to match: ours(A) vs [N]*ref(q) with q = A^4 or A^-4, up to sign/unit
        Rq = ref.parent(); q = Rq.gen()
        for sgn in (1, -1):
            cand = to_laurent(qint(N)) * LR(str(ref).replace('q', '(A^%d)' % (4 * sgn)).replace('^', '**')) if False else None
        # numeric comparison at A = 2 for q = A^4 and A^-4
        for k in (4, -4):
            val_ref = ref.subs(q=QQ(2) ** k) * qint(N).subs(A=2) if hasattr(ref, 'subs') else None
        print("       ours/[N] at A=2 :", (ours / to_laurent(qint(N)))(2) if (ours / to_laurent(qint(N))) in LR else "not divisible", "; sage at q=2^4:", ref(2 ** 4) if callable(ref) else ref.subs({ref.parent().gen(): 16}), " q=2^-4:", ref.subs({ref.parent().gen(): QQ(1) / 16}))
