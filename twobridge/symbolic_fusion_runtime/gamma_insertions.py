"""All gamma insertions from one base diagram's fused channel weights."""
from generic import F, power


def moments(weights, exponents):
    """Yield (k, bracket) using successive diagonal gamma actions.

    Weights already include the pairing norms and the base framing. Keep
    their channel labels: the scalar bracket at k=0 alone is insufficient.
    Missing cached exponents can be skipped without reevaluating a half word.
    """
    exponents = tuple(exponents)
    if any(type(k) is not int or k < 0 for k in exponents):
        raise ValueError('gamma exponents must be nonnegative integers')
    if any(a >= b for a, b in zip(exponents, exponents[1:])):
        raise ValueError('gamma exponents must be strictly increasing')
    if not exponents:
        return
    channels = [(value, -power(ch + ch + 2) - 1 / power(ch + ch + 2))
                for ch, value in weights.items() if value]
    previous = 0
    for k in exponents:
        step = k - previous
        if step:
            channels = [(value * eigenvalue ** step, eigenvalue)
                        for value, eigenvalue in channels]
        yield k, sum((value for value, _ in channels), F(0))
        previous = k
