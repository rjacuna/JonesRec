"""Diagonal meridian and gamma insertions in the same cut-tree basis.

BlockLayout fuses the first pair of its block first, then the whole block.
Only words with a certified empty slot between the meridian and gamma can
use this path. Other presentations retain the ordinary evaluator.
"""
from functools import lru_cache
import generic as G
import tuple_indices as TI


def specification(design, *, require_nested=True):
    """Validate shared words and return their nested insertion data, if adapted."""
    if 'transported_meridian' in design:
        word = design['designs']['U']['diagram']['instructions']
        cut, = [i for i,event in enumerate(word) if event[0]=='block_loop']
        _, p, n = word[cut]
        twist = design['transported_meridian']
        if require_nested and twist['position'] != p+1:
            return None
        return dict(prefix=word[:cut], right=word[cut+1:], p=p, n=n, **twist)
    cut = design.get('cutouts')
    if cut is None:
        return None
    prefix, middle, right = (cut[k] for k in
                             ('common_prefix', 'common_middle', 'common_right'))
    meridian, marker = cut['meridian'], cut['gamma']
    if (len(meridian) != 2 or meridian[0] != meridian[1]
            or len(meridian[0]) != 3 or meridian[0][0] != 'crossing'
            or type(meridian[0][1]) is not int or type(meridian[0][2]) is not int
            or meridian[0][2] not in (-1, 1)):
        raise ValueError('Expected one isolated full twist in the meridian slot.')
    if len(marker) != 3 or marker[0] != 'block_loop':
        raise ValueError('Expected a gamma block at the common cut.')
    for side in ('U', 'V'):
        expected = prefix + (meridian if side == 'V' else []) + middle + [marker] + right
        if expected != design['designs'][side]['diagram']['instructions']:
            raise ValueError('Shared pieces do not reconstruct the ' + side + ' word.')
    p, n = marker[1:]
    if type(p) is not int or type(n) is not int or p < 1 or n < 1:
        raise ValueError('Invalid gamma block position or length.')
    if middle or (require_nested and (meridian[0][1] != p + 1 or n < 2)):
        return None
    return {'prefix': prefix, 'right': right, 'p': p, 'n': n,
            'position': meridian[0][1], 'sign': meridian[0][2]}


@lru_cache(None)
def eigenvalue(a, b, e, sign):
    """t^(sign*(e(e+2)-a(a+2)-b(b+2))), in the generic-color domain."""
    if sign not in (-1, 1):
        raise ValueError('A full twist requires sign +1 or -1.')
    return G.twist(a, b, e, sign)**2


def diagonal_meridian(colors, states, p, n, sign):
    """Apply the full twist to states already in the nested block tree."""
    layout = TI.BlockLayout(colors, p, n)
    if n < 2:
        raise ValueError('The meridian pair needs two block strands.')
    a, b = colors[p:p+2]
    return {state: value * eigenvalue(a, b, layout.split(state)[1][0], sign)
            for state, value in states.items() if value}


def weights(colors, left, right, p, n, sign, norm):
    """Contract once and accumulate both families, without a V frontier."""
    layout = TI.BlockLayout(colors, p, n)
    if n < 2:
        raise ValueError('The meridian pair needs two block strands.')
    a, b = colors[p:p+2]
    result = {'U': {}, 'V': {}}
    for state, value in left.items():
        if state not in right:
            continue
        channel = layout.channel(state)
        e = layout.split(state)[1][0]
        term = value * right[state] * norm(colors, state, p, n)
        for side, contribution in (('U', term), ('V', term * eigenvalue(a, b, e, sign))):
            target = result[side]
            target[channel] = target.get(channel, G.F(0)) + contribution
    return {side: {c: v for c, v in row.items() if v} for side, row in result.items()}
