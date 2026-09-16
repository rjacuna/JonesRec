"""Compare a pmbasis.py output (operator mod p) with a rec_a.py output (integer operator) up to a scalar mod p."""
import sys, json
a = json.load(open(sys.argv[1])); b = json.load(open(sys.argv[2])); p = a['p']
A = {(bb, j, e): v % p for bb, j, e, v in a['terms']}
B = {(bb, j, e): v % p for bb, j, e, v in b['coefficients']}
# align q-exponents (pmbasis fixes the minimum exponent per its own normalisation)
ea = min(e for (_, _, e) in A); eb = min(e for (_, _, e) in B)
A = {(bb, j, e - ea): v for (bb, j, e), v in A.items()}; B = {(bb, j, e - eb): v for (bb, j, e), v in B.items()}
ja = min(j for (_, j, _) in A); jb = min(j for (_, j, _) in B)
A = {(bb, j - ja, e): v for (bb, j, e), v in A.items()}; B = {(bb, j - jb, e): v for (bb, j, e), v in B.items()}
k = min(A); s = A[k] * pow(B[k], p - 2, p) % p if k in B else None
print("terms: pmbasis %d, rec_a %d; same support: %s" % (len(A), len(B), set(A) == set(B)))
if s is not None: print("proportional mod p:", all(A[t] == (s * B[t]) % p for t in A) and set(A) == set(B))
