"""Chinese-remainder several pmbasis.py outputs (the same operator mod different primes) into an integer operator.
Each JSON has 'p' and 'terms' [[b,j,e,c]].  The supports must agree; the operators are normalised by the coefficient
of a reference term, CRT'd, rationally reconstructed, and denominators/content cleared.  Output uses sparse [shift degree, multiplier degree, q exponent, coefficient] rows.

    sage -python crt_pm.py OUT.json IN1.json IN2.json ...
"""
import sys, json
from sage.all import ZZ, QQ, CRT_list, lcm, gcd
out = sys.argv[1]; ins = [json.load(open(f)) for f in sys.argv[2:]]
supports = [set((b, j, e) for b, j, e, c in d['terms']) for d in ins]
# align exponent origins (pmbasis normalises the minimum q-exponent to the F normalisation, which is prime independent,
# but be safe: shift each to min e = 0 and min j = 0)
def norm(d):
    ts = {(b, j, e): c for b, j, e, c in d['terms']}
    e0 = min(e for (_, _, e) in ts); j0 = min(j for (_, j, _) in ts)
    return {(b, j - j0, e - e0): c for (b, j, e), c in ts.items()}
ops = [norm(d) for d in ins]; primes = [ZZ(d['p']) for d in ins]
supp = set(ops[0])
if any(set(o) != supp for o in ops):
    print("supports differ between primes:", [len(o) for o in ops]); 
    supp = set.intersection(*[set(o) for o in ops])
ref = min(supp)
vals = {}
for o, p in zip(ops, primes):
    inv = pow(int(o[ref]), int(p) - 2, int(p))
    for t in supp: vals.setdefault(t, []).append((int(o[t]) * inv) % int(p))
N = ZZ(1)
for p in primes: N *= p
res = {}
fail = 0
for t in sorted(supp):
    x = ZZ(CRT_list([ZZ(v) for v in vals[t]], primes))
    try: res[t] = QQ(x.rational_reconstruction(N))
    except Exception:
        fail += 1; res[t] = QQ(x - N if x > N // 2 else x)
den = lcm([v.denominator() for v in res.values()]); res = {t: ZZ(v * den) for t, v in res.items()}
g = gcd(list(res.values())); res = {t: v // g for t, v in res.items()}
maxbits = max(abs(v).nbits() for v in res.values())
print("primes: %d (modulus %d bits); terms %d; rational reconstruction failures %d; largest coefficient %d bits" % (len(primes), N.nbits(), len(res), fail, maxbits))
json.dump({'order': max(b for (b, j, e) in res), 'Mdeg': max(j for (b, j, e) in res), 'valid': None, 'kernel_dim': None, 'minimal_dim': None,
           'primes': [int(p) for p in primes], 'reconstruction_failures': fail,
           'coefficients': [[int(b), int(j), int(e), int(c)] for (b, j, e), c in sorted(res.items())]}, open(out, 'w'), indent=1)
print("wrote", out)
