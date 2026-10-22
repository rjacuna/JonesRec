"""Regression: finite residuals count only on the current checker's regular tail."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sage.all import QQ
from minimality.numeric import Arithmetic, B, K, Sequence

g = QQ(2)
x = B.gen()
arithmetic = Arithmetic(g)
factor = [K(-1), K(1)]


def check(quotient):
    # Form P = quotient * factor in the Ore ring.
    operator = [K(0)] * 3
    for i, a in enumerate(quotient):
        for j, b in enumerate(factor):
            operator[i + j] += a * arithmetic.sigma(b, i)
    residual = [QQ(1)]
    for n in range(30):
        residual.append(-quotient[0](g**n) * residual[-1] / quotient[1](g**n))
    values = [QQ(0)]
    for value in residual:
        values.append(values[-1] + value)
    return Sequence(operator, dict(enumerate(values)), arithmetic, 0).test(factor)


late = check([K(8-x), K(1)])
assert late['window_start'] == 4 and late['annihilates_germ']
nonzero = check([K(-2), K(1)])
assert nonzero['window_start'] == 0 and not nonzero['annihilates_germ']
assert arithmetic.regular((x-8)*(x-32)*(x-3)*(x+4)) == 6
assert arithmetic.regular(x-3) == 0
assert arithmetic.regular(x-1) == 1
print('current minimality window tests pass')
