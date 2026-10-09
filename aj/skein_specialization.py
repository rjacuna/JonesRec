"""Exact classical specialization/CRT audit for the 8_11 skein calculation.

Run with ``sage -python aj/skein_specialization.py``.  The topological
identification of the A=1 skein module with the character algebra uses the
spin change A=1 -> A=-1 and the two-bridge skein theorem; it is an external
input, not proved by this script.  Coordinates below are transported trace
coordinates, x=tr(a), z=tr(ab), not unadjusted A=1 skein generators.

The script checks a generic CRT over Q(x), actual peripheral word matrices
over Q(M), and characteristic polynomials.  No finite-window Jones test is
used as an all-index theorem.  Optional database comparison is read-only.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sqlite3
import time

from sage.all import QQ, PolynomialRing, identity_matrix, matrix, prod

from riley import schubert_word

ROOT = Path(__file__).resolve().parents[1]


def encode_polynomial(p):
    """A univariate polynomial over Q(x): rational coefficient arrays."""
    return [dict(numerator=[str(a) for a in c.numerator().list()],
                 denominator=[str(a) for a in c.denominator().list()])
            for c in p.list()]


def audit(compare_store=False):
    started = time.monotonic()
    source = ROOT / "aj/data/character_curves.json"
    data = json.loads(source.read_text())["K811"]
    X = PolynomialRing(QQ, "x")
    x = X.gen()
    Kx = X.fraction_field()
    Z = PolynomialRing(Kx, "z")
    z = Z.gen()
    fs = [z - (x*x-2)] + [Z(sum(c*x**i*z**j for i,j,c in f["coefficients"]))
                             for f in data["factors"]]
    phi = Z(sum(c*x**i*z**j for i,j,c in data["coefficients"]))
    assert fs[1]*fs[2] == phi
    full = prod(fs)
    assert full.gcd(full.derivative()) == 1
    pairs = []
    for i in range(3):
        for j in range(i+1, 3):
            d, a, b = fs[i].xgcd(fs[j])
            assert d == 1 and a*fs[i]+b*fs[j] == 1
            resultant = fs[i].resultant(fs[j])
            assert resultant != 0
            pairs.append(dict(i=i,j=j,resultant=str(resultant),
                              bezout_a=encode_polynomial(a),
                              bezout_b=encode_polynomial(b)))
    idempotents = []
    for i, f in enumerate(fs):
        cofactor = full // f
        d, a, b = cofactor.xgcd(f)
        assert d == 1
        e = (a*cofactor) % full
        assert (e*e-e) % full == 0
        assert all(e % g == (1 if i == j else 0) for j,g in enumerate(fs))
        idempotents.append(e)
    assert (sum(idempotents)-1) % full == 0
    assert all((idempotents[i]*idempotents[j]) % full == 0
               for i in range(3) for j in range(i+1,3))
    print("CRT checked: ranks 1 + 3 + 10; orthogonal idempotents sum to 1", flush=True)

    Mpoly = PolynomialRing(QQ, "M")
    M = Mpoly.gen()
    KM = Mpoly.fraction_field()
    M = KM(M)
    Y = PolynomialRing(KM, "z")
    y = Y.gen()
    SL = PolynomialRing(KM, "L")
    L = SL.gen()
    xm = M+1/M
    factors = [Y([c(xm) for c in f.list()]) for f in fs]
    w = schubert_word(data["p"], data["q"])
    exponent = -2*sum(e for _,e in w)
    records = []
    norm = SL(1)
    for i, f in enumerate(factors):
        Q = Y.quotient(f, "t")
        t = Q.gen()
        u = M*M+M**(-2)-t
        A = matrix(Q, [[M,1],[0,1/M]])
        # The abelian character is represented by a=b. The usual Riley
        # eigenvalue pair at u=0 need not satisfy the group relation.
        B = A if i == 0 else matrix(Q, [[M,0],[-u,1/M]])
        def inverse(v):
            return matrix(Q, [[v[1,1],-v[0,1]],[-v[1,0],v[0,0]]])
        def word(letters):
            out = identity_matrix(Q,2)
            for is_a,e in letters:
                v = A if is_a else B
                out *= v if e == 1 else inverse(v)
            return out
        W = word(w)
        assert W*A == B*W
        longitude = word(list(reversed(w)))*W*A**exponent
        assert longitude.det() == 1
        assert longitude*A == A*longitude and longitude[1,0] == 0
        # This audit uses reciprocal longitude. The raw stored forward-shift
        # operator uses Schubert longitude; its L powers are reversed below.
        lam = inverse(longitude)[0,0]
        rank = int(f.degree())
        columns = [[(lam*t**j).lift()[k] for k in range(rank)] for j in range(rank)]
        action = matrix(KM, columns).transpose()
        cp = SL(action.charpoly("L"))
        assert cp.degree() == rank and cp.is_monic()
        if i == 0:
            assert lam == 1 and cp == L-1
        if i == 1:
            assert lam == -M**(-6) and cp == (L+M**(-6))**3
        if i == 2:
            assert cp(-M**(-6)) != 0 and cp(1) != 0
            assert cp.gcd(cp.derivative()) == 1
            # An exact cyclicity witness at a regular rational fiber suffices
            # to prove that the generic Krylov determinant is nonzero.
            krylov = matrix(QQ, [[(lam**j).lift()[k](2) for j in range(rank)]
                                 for k in range(rank)])
            assert krylov.det() != 0
        norm *= cp
        records.append(dict(rank=rank,longitude=encode_polynomial(lam.lift()),
                            charpoly=encode_polynomial(cp),
                            charpoly_text=str(cp),
                            scalar=bool(i<2)))
        print("Longitude checked on rank",rank,"summand",flush=True)

    comparison = None
    if compare_store:
        db = ROOT / "out/jonesrec_ops.sqlite"
        with sqlite3.connect(db.as_uri()+"?mode=ro",uri=True) as con:
            row = con.execute("SELECT id,coeffs FROM ops WHERE knot='8_11' AND kind='A' "
                              "ORDER BY valid DESC,ord,terms,id DESC LIMIT 1").fetchone()
        if row is None:
            raise RuntimeError("No stored 8_11 operator")
        cs = {}
        for b,j,e,v in json.loads(row[1]):
            cs[b,j] = cs.get((b,j),0)+v
        cs = {bj:c for bj,c in cs.items() if c}
        order = max(b for b,j in cs)
        epsilon = SL(sum(c*L**(order-b)*M**(2*j) for (b,j),c in cs.items()))
        assert epsilon.degree() == 13
        monic_epsilon = epsilon.monic()
        assert norm == monic_epsilon*(L+M**(-6))
        comparison = dict(operator_id=row[0],epsilon_degree=13,norm_degree=14,
                          epsilon_orientation="reciprocal: L exponent order-b, not raw forward b",
                          epsilon_trefoil_exponent=2,norm_trefoil_exponent=3,
                          reduced_boundary_degree=12,
                          candidate_degree_bounds=[12,14],
                          exact_identity="full_norm = monic(epsilon) * (L+M^-6)",
                          all_index_annihilation_proved=False,
                          minimality_proved=False)
        print("Stored comparison checked: full norm = monic(epsilon)*(L+M^-6)",flush=True)

    return dict(schema="jonesrec.k811-classical-crt.v1",
                source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                base="Q(x), then x=M+M^-1 over Q(M)",
                topological_input="external: spin change and two-bridge skein theorem",
                global_crt_asserted=False,full_rank=14,reduced=True,
                factors=[encode_polynomial(f) for f in fs],bezout=pairs,
                idempotents=[encode_polynomial(e) for e in idempotents],
                longitude_orientation="inverse of Schubert peripheralWord(27,17)",
                raw_forward_orientation="Schubert peripheralWord(27,17); trefoil factor L+M^6",
                summands=records,comparison=comparison,
                seconds=round(time.monotonic()-started,3))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compare-store",action="store_true")
    p.add_argument("--output",type=Path,
                   default=ROOT/"aj/data/k811_skein_specialization.json")
    args = p.parse_args()
    result = audit(args.compare_store)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print("Saved",args.output,flush=True)
