"""Generic exact core moments: two/four objects, optional pivotal splitting.

Every contraction supplies all annular colors at one dual pairing. Coordinates
are recovered separately from proved cut bounds. No Jones colors are probed.
"""
import time
from parallel_backend import ordered_map, width
from fractions import Fraction
from sage.all import PolynomialRing, QQ, lcm
from mixed_fusion_tree import KL, cup, cap, act
from fusion_block_loop import apply_loop, colored_weight, channels
from fusion_bilinear import norm, step
from punctured_fusion import compile_morse
from skein_store import digest
from annihilation_checks import implementation_manifest, preserve_sources
from le_geometry import as_curve
from u_support import writhe

VERSION = 'u-moments-v2.0.0'


def loop(colors, vector, p, length, weight):
    if length == 4:
        return apply_loop(colors, vector, p, length, weight=weight)
    if length != 2:
        raise ValueError('only certified two/four-object blocks implemented')
    if p == 0:
        return {s: v*weight(s[0]) for s, v in vector.items() if v*weight(s[0])}
    a, b = colors[p:p+2]; out = {}
    for state, value in vector.items():
        u = state[p-2] if p > 1 else colors[0]
        i, total = state[p-1:p+1]
        for d in channels(a, b):
            if not KL.admissible(u, d, total):
                continue
            forward = KL.recouple(u, a, i, b, total, d)*weight(d)
            if not forward:
                continue
            for j in channels(u, a):
                if not KL.admissible(j, b, total):
                    continue
                coefficient = forward*KL.recouple(a, b, d, total, u, j)
                if coefficient:
                    target = state[:p-1]+(j,)+state[p:]
                    out[target] = out.get(target, KL.R(0))+value*coefficient
    return {s: v for s, v in out.items() if v}


def compile_curve(points, store=None, shear=10):
    manifest = implementation_manifest()
    design = {'schema': VERSION+'-diagram', 'points': [[str(c) for c in v] for v in points],
              'shear': str(shear), 'implementation': digest(manifest)}
    task = digest(design)
    if store:
        preserve_sources(store, task, manifest); store.put(task, 'input', 0, design)
        old = store.get(task, 'diagram', 0)
        if old is not None:
            return old, task
    diagram = compile_morse([points], horizontal_shear=Fraction(shear), loop_slice=Fraction(1, 2))
    block = next(e for e in diagram['instructions'] if e[0] == 'block_loop')
    if block[2] not in (2, 4):
        raise ValueError('unsupported core block length')
    diagram['original_bracket_writhe'] = writhe(as_curve(points))
    if store:
        store.put(task, 'diagram', 0, diagram)
    return diagram, task


def instruction(colors, values, event, reverse=False):
    if event[0] == 'block_loop':
        P = PolynomialRing(KL.R, 'w'); w = P.gen()
        return colors, loop(colors, values, *event[1:], weight=lambda d: w**d)
    return step(colors, values, event, reverse=reverse)


def fraction_free_step(colors, values, event, scale):
    """Clear local matrix denominators ONCE for the whole layer.

    values are polynomials in A,w; the actual vector equals scale*values.
    Local F/R rules are evaluated on basis states, never on large fractions.
    """
    P = values[next(iter(values))].parent() if values else PolynomialRing(QQ, names=('A', 'w'))
    aa, ww = P.gens(); W = PolynomialRing(KL.R, 'w')
    transitions = {}; denominators = []; boundary = None
    for state in values:
        target_colors, image = instruction(colors, {state: KL.R(1)}, event)
        if boundary is not None and boundary != target_colors:
            raise ValueError('inconsistent local boundary')
        boundary = target_colors
        transitions[state] = {s: W(c) for s, c in image.items()}
        denominators += [c.denominator() for value in image.values() for c in W(value).coefficients()]
    denominator = lcm(denominators) if denominators else KL.R(1)
    out = {}
    for state, image in transitions.items():
        for target, value in image.items():
            coefficient = P(0)
            for d, c in value.dict().items():
                polynomial = KL.R(c*denominator)
                if polynomial.denominator() != 1:
                    raise ValueError('local denominator clearing failed')
                coefficient += sum(QQ(v)*aa**int(e)*ww**int(d)
                                   for e, v in polynomial.numerator().dict().items())
            out[target] = out.get(target, P(0))+values[state]*coefficient
    return boundary or colors, {s: v for s, v in out.items() if v}, scale/KL.R(denominator)


def evaluate(diagram, a, b, store=None, task=None, max_states=100000,
             method='forward', progress=False, checkpoint_every=20):
    if not 0 <= b <= a:
        raise ValueError('inadmissible puncture labels')
    if method not in ('forward', 'bilinear', 'fraction-free'):
        raise ValueError('unknown moment method')
    if store is not None and task is None:
        raise ValueError('task identity required')
    W = PolynomialRing(KL.R, 'w'); w = W.gen(); seed = (2*b,)
    events = diagram['instructions']; core = next(i for i, e in enumerate(events) if e[0] == 'block_loop')
    binding = {'diagram': digest(diagram), 'punctures': [a, a, 2*b], 'method': method, 'version': VERSION}
    if store:
        store.put(task, 'input', 0, binding)
        old = store.get(task, 'result', 0)
        if old is not None:
            return W(old['moments']), old['stats']
    started = time.monotonic(); peak = 1
    def contract(sequence, direction, fraction_free=False):
        nonlocal peak
        colors = (a, a); start = 0; scale = KL.R(1)
        P = PolynomialRing(QQ, names=('A', 'w')) if fraction_free else W
        values = {seed: P(1)}
        kind = 'moment_frontier_'+direction
        if store:
            slots = store.slots(task, kind)
            if slots:
                start = max(map(int, slots)); old = store.get(task, kind, start)
                if old['layer'] != start or start > len(sequence):
                    raise ValueError('invalid moment checkpoint')
                colors = tuple(old['colors']); values = {tuple(s): P(v) for s, v in old['values']}
                scale = KL.R(old['scale']); peak = max(peak, old['peak'])
        def save(layer):
            if store:
                store.put(task, kind, layer, {'layer': layer, 'colors': list(colors),
                          'values': [[list(s), str(v)] for s, v in sorted(values.items())],
                          'scale': str(scale), 'peak': peak})
        for n, event in enumerate(sequence[start:], start):
            if not values:
                # Preserve boundary transitions even for the zero vector.
                colors, values = instruction(colors, {}, event, reverse=direction == 'backward')
            elif fraction_free:
                colors, values, scale = fraction_free_step(colors, values, event, scale)
            else:
                colors, values = instruction(colors, values, event, reverse=direction == 'backward')
            peak = max(peak, len(values)); guarded = max_states is not None and len(values) > max_states
            if (n+1) % checkpoint_every == 0 or n+1 == len(sequence) or guarded:
                save(n+1)
            if progress and ((n+1) % 20 == 0 or guarded):
                print('MOMENT', method, a, b, direction, n+1, '/', len(sequence),
                      'states', len(values), 'seconds', round(time.monotonic()-started, 3), flush=True)
            if guarded:
                raise RuntimeError('moment state guard; complete frontier saved')
        if fraction_free:
            values = {s: W(sum(KL.R(c)*KL.A**int(i)*w**int(j) for (i, j), c in value.dict().items()))*scale
                      for s, value in values.items()}
        return colors, values
    if method == 'bilinear':
        def half(direction):
            sequence = events[:core] if direction=='forward' else list(reversed(events[core+1:]))
            boundary,values=contract(sequence,direction)
            return list(boundary),[[list(s),str(v)] for s,v in values.items()],peak
        halves=ordered_map('bilinear',half,['forward','backward'],key=task)
        colors,other = [tuple(h[0]) for h in halves]
        left,right = [{tuple(s):W(v) for s,v in h[1]} for h in halves]
        peak=max([peak]+[h[2] for h in halves])
        if colors != other:
            raise ValueError('pivotal boundary mismatch')
        left = loop(colors, left, *events[core][1:], weight=lambda d: w**d)
        peak = max(peak, len(left))
        value = sum(left.get(s, W(0))*c*norm(tuple(colors), s) for s, c in right.items())/norm((a, a), seed)
    else:
        colors, values = contract(events, 'forward', fraction_free=method == 'fraction-free')
        if colors != (a, a) or set(values)-{seed}:
            raise ValueError('invalid relative moment closure')
        value = values.get(seed, W(0))
    value = W(value)*(-KL.A**3)**(diagram['original_bracket_writhe']-diagram['writhes'][0])
    stats = {'method': method, 'peak_states': peak, 'events': len(events),
             'peak_objects': diagram['peak_objects'], 'version': VERSION,
             'symbolic_A': True, 'coordinate_polynomial_reconstructed': False}
    if store:
        store.put(task, 'result', 0, {'moments': str(value), 'stats': stats})
    return value, stats


def colors(moments, maximum):
    return [sum(c*colored_weight(j, d) for d, c in moments.dict().items()) for j in range(maximum+1)]
