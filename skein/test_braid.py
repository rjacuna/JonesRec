from recoupling import *
def apply(cb, vec, word):
    for l in word: vec = cb.act(vec, abs(l), 1 if l > 0 else -1)
    return vec
def vec_eq(u, v):
    keys = set(u) | set(v)
    return all(u.get(k, R(0)) == v.get(k, R(0)) for k in keys)
for n in (1, 2):
    cb = ColouredBraid(3, n)
    ok = True
    for t in cb.trees():
        u = apply(cb, {t: R(1)}, [1, 2, 1]); v = apply(cb, {t: R(1)}, [2, 1, 2])
        if not vec_eq(u, v): ok = False; print("  braid relation fails at tree", t, "n =", n); break
    print("n=%d braid relation s1 s2 s1 = s2 s1 s2:" % n, ok)
    ok = True
    for t in cb.trees():
        u = apply(cb, {t: R(1)}, [2, -2])
        if not vec_eq(u, {t: R(1)}): ok = False; print("  s2 s2^-1 != id at", t, u); break
    print("n=%d s2 invertible:" % n, ok)
    # Markov: closure of s1 on 2 strands vs closure of s1 s2 on 3 strands (both unknots with writhe 1, 2)
    a = markov_closure([1], 2, n); b = markov_closure([1, 2], 3, n)
    print("n=%d Markov: closure(s1)=%s  closure(s1 s2)=%s  ratio=%s  (expect 1/twist(n,n,0)=%s)" % (n, a, b, b / a, 1 / twist(n, n, 0)))
    b2 = markov_closure([1, -2], 3, n)
    print("n=%d Markov with s2^-1: closure(s1 s2^-1)=%s ratio to closure(s1)=%s (expect twist=%s)" % (n, b2, b2 / a, twist(n, n, 0)))
