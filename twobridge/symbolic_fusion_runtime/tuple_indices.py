"""Checked tuple operations shared by every fusion execution backend.

The length and index laws are proved, for arbitrary sizes, in
lean/JonesRec/SkeinUV/TupleIndexSafety.lean. This small module keeps Python's
negative-index and truncating-slice behavior outside the accepted domain.
No scalar formulas or channel bounds are chosen here.
"""


def check_state(colors, state):
    if len(state) != max(0, len(colors) - 1):
        raise ValueError('fusion state length does not match boundary')


def event_layout(colors, event, reverse=False):
    if not isinstance(event, (tuple, list)) or not event:
        raise ValueError('invalid Morse event')
    kind, *args = event
    if reverse:
        kind = {'cup': 'cap', 'cap': 'cup'}.get(kind, kind)
    arity = 2 if kind == 'crossing' else 1
    if kind not in ('crossing', 'cup', 'cap') or len(args) != arity:
        raise ValueError('invalid Morse event')
    p = args[0]
    if type(p) is not int:
        raise ValueError('Morse position must be an integer')
    if kind == 'crossing':
        if not 1 <= p < len(colors) or type(args[1]) is not int or args[1] not in (-1, 1):
            raise ValueError('invalid crossing position or sign')
    elif kind == 'cup':
        if not 0 <= p <= len(colors):
            raise ValueError('invalid cup position')
    else:
        if not 0 <= p or p + 1 >= len(colors):
            raise ValueError('invalid cap position')
        if colors[p] != colors[p + 1]:
            raise ValueError('cap colors differ')
    return kind, args


def next_colors(colors, kind, p, one):
    event_layout(colors, (kind, p, 1) if kind == 'crossing' else (kind, p))
    if kind == 'crossing':
        return colors[:p-1] + (colors[p], colors[p-1]) + colors[p+1:]
    if kind == 'cup':
        return colors[:p] + (one, one) + colors[p:]
    return colors[:p] + colors[p+2:]


def crossing_context(colors, state, k):
    event_layout(colors, ('crossing', k, 1))
    check_state(colors, state)
    if k == 1:
        return state[0], None, None
    return state[k-2], state[k-3] if k >= 3 else colors[0], state[k-1]


def previous(colors, state, p):
    check_state(colors, state)
    if type(p) is not int or not 1 <= p <= len(colors):
        raise ValueError('invalid previous-channel position')
    return state[p-2] if p > 1 else colors[0]


def replace(state, position, value):
    if not 0 <= position < len(state):
        raise ValueError('invalid replacement index')
    return state[:position] + (value,) + state[position+1:]


def cup_head(colors, state, zero):
    check_state(colors, state)
    return (zero, colors[0]) + state if colors else (zero,)


def cup_insert(state, p, channel, previous_color):
    if type(p) is not int or not 1 <= p <= len(state)+1:
        raise ValueError('invalid insertion index')
    return state[:p-1] + (channel, previous_color) + state[p-1:]


def cap_context(colors, state, p):
    event_layout(colors, ('cap', p))
    check_state(colors, state)
    if p == 0:
        return None, state[0], None
    return previous(colors, state, p), state[p-1], state[p]


def cap_remove(colors, state, p):
    event_layout(colors, ('cap', p))
    check_state(colors, state)
    if p == 0:
        return state[2:] if len(colors) > 2 else ()
    return state[:p-1] + state[p+1:]


class BlockLayout:
    def __init__(self, colors, p, n):
        if type(p) is not int or type(n) is not int or not 1 <= p or not 1 <= n or p+n > len(colors):
            raise ValueError('invalid fusion block')
        self.colors, self.p, self.n = colors, p, n
        self.block = colors[p:p+n]

    def split(self, state):
        check_state(self.colors, state)
        p, n = self.p, self.n
        return state[:p-1], state[p-1:p+n-2], state[p+n-2:]

    def check_group(self, prefix, local, suffix):
        if (len(prefix) != self.p-1 or len(local) != self.n-1 or
                len(suffix) != len(self.colors)-self.p-self.n+1):
            raise ValueError('fusion group length does not match block')

    def parameters(self, prefix, local, suffix, stage):
        self.check_group(prefix, local, suffix)
        if type(stage) is not int or not 0 <= stage < self.n-1:
            raise ValueError('invalid fusion stage')
        return (prefix[-1] if prefix else self.colors[0],
                self.block[0] if stage == 0 else local[stage-1],
                local[stage], self.block[stage+1],
                suffix[0] if stage == self.n-2 else local[stage+1])

    def join(self, prefix, local, suffix):
        self.check_group(prefix, local, suffix)
        return prefix + local + suffix

    def channel(self, state):
        check_state(self.colors, state)
        return self.colors[self.p] if self.n == 1 else state[self.p+self.n-3]

    def norm_parts(self, state):
        prefix, local, suffix = self.split(state)
        return (self.colors[0], zip(self.colors[1:self.p], prefix),
                self.block[0], zip(self.block[1:], local), suffix[0],
                zip(self.colors[self.p+self.n:], suffix[1:]))
