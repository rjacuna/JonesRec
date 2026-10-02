"""Actual 8_11 braid source as a three-edge Newton channel network.

Generic recoupling-to-Newton transformation; finite replay is evidence for
the source conversion, not an all-color theorem. Two interior channels have
two incident edge indices, which the current four-state 5_2 model omits.
"""
import argparse
from functools import lru_cache
import hashlib
import json
from math import prod
from pathlib import Path
import sys
import time
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'aj'))
from sage.all import GF, QQ
from knot_sum import Compiler, evaluate
from pretty import load
from certificate_811_local import WORD, OUT


def evaluator(v, include_channels=False):
    R = v.parent()
    @lru_cache(None)
    def qi(m):
        return (v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fact(m):
        return prod((qi(j) for j in range(1, m+1)), start=R(1))
    @lru_cache(None)
    def channel(alpha, n, ks):
        # alpha=2: positive doubled twist; alpha=-1,-3: signed inverse twists.
        return sum(((R(-1)**(j if alpha % 2 else 0))*v**(alpha*j*(j+1))*qi(2*j+1)*
                    prod((fact(j+k)/fact(j-k) for k in ks), start=R(1))
                    for j in range(max(ks), n+1)), R(0))
    def value(n):
        h = [(-1)**k*fact(n-k)/(fact(k)**2*fact(n+k+1)) for k in range(n+1)]
        return v**(-2*n*(n+2))/qi(n+1)*sum(
            (h[k1]*h[k2]*h[k3]*channel(2,n,(k1,))*channel(-1,n,(k1,k2))*
             channel(2,n,(k2,k3))*channel(-3,n,(k3,))
             for k1 in range(n+1) for k2 in range(n+1) for k3 in range(n+1)), R(0))
    if include_channels:
        def top(alpha,n,ks):
            j=n+1
            if j<max(ks):return R(0)
            return ((R(-1)**(j if alpha%2 else 0))*v**(alpha*j*(j+1))*qi(2*j+1)*
                    prod((fact(j+k)/fact(j-k) for k in ks),start=R(1)))
        return value,channel,top
    return value


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--windows', type=int, default=3)
    ap.add_argument('--source-colors', type=int, default=3)
    ap.add_argument('--symbolic-source-colors',type=int,default=0,
                    help='also compare exact rational functions in the braid variable A')
    ap.add_argument('--prime', type=int, default=1000003)
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    source = Compiler().compile(WORD, 4, collapse_runs=True, simplify_support=True)
    exact = evaluator(QQ(4))  # A=2, v=A^2
    for n in range(args.source_colors):
        if exact(n) != evaluate(source, n, QQ(2)):
            raise ArithmeticError(('Newton-network actual-source mismatch', n))
    if args.symbolic_source_colors:
        from sage.all import PolynomialRing
        S=PolynomialRing(QQ,'A');A=S.fraction_field().gen();symbolic=evaluator(A**2)
        for n in range(args.symbolic_source_colors):
            if symbolic(n)!=evaluate(source,n,A):
                raise ArithmeticError(('symbolic Newton-network actual-source mismatch',n))
    print(json.dumps(dict(phase='source_replay', exact_actual_braid_colors=args.source_colors,
                          seconds=time.perf_counter()-start)), flush=True)
    p = args.prime
    field = GF(p)
    A = field(2)
    q = A**(-4)
    modular = evaluator(A**2)
    op, _ = load('8_11', 'A')
    order = max(b for b, j, e in op)
    seq_start = time.perf_counter()
    values = [modular(n) for n in range(order+args.windows)]
    seq_seconds = time.perf_counter()-seq_start
    qp = {e: q**e for b, j, e in op}
    for n in range(args.windows):
        Qp = {j: q**(j*n) for b, j, e in op}
        a = [field(0)]*(order+1)
        for (b,j,e), c in op.items():
            a[b] += c*qp[e]*Qp[j]
        residual = sum((c*values[n+i] for i, c in enumerate(a)), field(0))
        if residual:
            raise ArithmeticError(('stored Ahat network window mismatch', n, residual))
    report = dict(knot='8_11', word=WORD, writhe=4,
                  target_order=order, target_terms=len(op),
                  target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                  exact_actual_braid_source_colors=args.source_colors,
                  exact_symbolic_braid_source_colors=args.symbolic_source_colors,
                  modular_stored_operator_windows=args.windows, prime=p, A=2,
                  sequence_generation_seconds=seq_seconds, seconds=time.perf_counter()-start,
                  source_formula='v^(-2n(n+2))/[n+1] sum_k1,k2,k3 H(n,k1)H(n,k2)H(n,k3) '
                                 'Z_2(n,k1) Z_-1(n,k1,k2) Z_2(n,k2,k3) Z_-3(n,k3)',
                  H='(-1)^k [n-k]!/([k]!^2 [n+k+1]!)',
                  Z='sum_j=max(ks)..n (-1)^(j if alpha odd) v^(alpha*j(j+1)) '
                    '[2j+1] product_k in ks [j+k]!/[j-k]!',
                  source_channel_graph=[['e1','c0'],['c0','e4'],['e4','c3']],
                  channel_weight_exponents=dict(e1=2,c0=-1,e4=2,c3=-3),
                  remaining_source_to_state_gap='Source interpretation of the separately derived '
                    'two-index shift states and their tensor assembly in Lean; fixed-Ahat flux '
                    'and three outer edge sums with moving support.',
                  all_color_source_equality_proved_in_Lean=False,
                  fixed_Ahat_certificate_found=False, ann_all_proved=False)
    path = OUT/'network_source_replay.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
