"""Select and simplify the three marked diagrams used in AJ §2.4."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from le_geometry import as_curve
from punctured_fusion import compile_morse
from tangle_words import simplify_preserving_cut
from u_support import writhe
from vertex_perturbation import sweep_vertex


def projection_cells(polygon, expected):
    """Sweep horizontal viewing directions for the fixed z sweep and gamma disk.

    Write screen x as x+s*y (constant offsets do not affect ordering).
    Two monotone edges cross precisely when their projected differences at the
    ends of their common height interval have opposite signs. Each sign can
    change only at a rational slope. The two vertical punctures are included.
    """
    points = [sweep_vertex(p) for p in polygon]
    edges = list(zip(points, points[1:]+points[:1]))
    size = len(edges)
    lo = min(p[2] for p in points)-1
    hi = max(p[2] for p in points)+1
    edges.extend([((F(x), F(1), lo), (F(x), F(1), hi)) for x in (1, 5)])
    def xy(edge, height):
        a, b = edge
        u = (height - a[2]) / (b[2] - a[2])
        return tuple(a[i] + u * (b[i] - a[i]) for i in (0, 1))

    changes = Counter()
    initial = sum((points[i-1][2] - p[2]) * (points[(i+1) % size][2] - p[2]) > 0
                  for i, p in enumerate(points))
    for (i, first), (j, second) in combinations(enumerate(edges), 2):
        if j < size and j-i in (1, size-1):
            continue  # Adjacent edges share a vertex.
        lower = max(min(v[2] for v in edge) for edge in (first, second))
        upper = min(max(v[2] for v in edge) for edge in (first, second))
        if lower >= upper:
            continue
        signs = []
        roots = []
        for height in (lower, upper):
            (x, y), (xx, yy) = xy(first, height), xy(second, height)
            dx, dy = x-xx, y-yy
            signs.append(-dy if dy else dx)  # Sign as slope tends to minus infinity.
            if dy:
                roots.append(-dx/dy)
        crosses = signs[0] * signs[1] < 0
        initial += crosses
        for root, count in sorted(Counter(roots).items()):
            if count % 2:
                changes[root] += -1 if crosses else 1
                crosses = not crosses

    # Split also at swaps at the physical disk, even if the word length is unchanged.
    height = F(1, 2)
    cut = [xy(edge, height) for edge in edges
           if min(v[2] for v in edge) < height < max(v[2] for v in edge)]
    for (x, y), (xx, yy) in combinations(cut, 2):
        if y != yy:
            changes.setdefault(-(x-xx)/(y-yy), 0)
    bounds = [None, *sorted(changes), None]
    cells = []
    for lower, upper in zip(bounds, bounds[1:]):
        if lower is not None:
            initial += changes[lower]
        slope = sample(lower, upper)
        ordered = sorted(cut, key=lambda p: p[0] + slope*p[1])
        enclosed = [i for i, (x, y) in enumerate(ordered)
                    if F(1,4) < x < F(23,4) and F(1,4) < y < F(7,4)]
        if len(enclosed) == expected and enclosed[-1]-enclosed[0]+1 == expected:
            cells.append((initial, lower, upper))
    return cells


def sample(lo, hi, fraction=F(1,2)):
    if lo is None:
        return hi-1/fraction if hi is not None else F(-4)
    if hi is None:
        return lo+1/fraction
    middle = lo+(hi-lo)*fraction
    if fraction == F(1,2):
        # Prefer a small rational angle when a whole interval works.
        for denominator in (8, 64, 512):
            candidate = middle.limit_denominator(denominator)
            if candidate and lo < candidate < hi:
                return candidate
    return middle


def select_projection(polygon, expected, compile_candidate):
    """Try the side view first, then certify a word attaining the cell lower bound."""
    cells = projection_cells(polygon, expected)
    if not cells:
        raise ValueError('No consecutive gamma block in the horizontal direction sweep.')
    bound = min(count for count, _, _ in cells)
    tried = set()
    rejected = {}

    def candidates():
        yield F(-4)
        for count, lower, upper in cells:
            if count == bound:
                for fraction in (F(1,2), F(1,3), F(2,3)):
                    yield sample(lower, upper, fraction)

    for slope in candidates():
        if not slope or slope in tried:
            continue
        tried.add(slope)
        tangent = -1 / slope
        try:
            result, word = compile_candidate(tangent)
            marker = next(event for event in word if event[0] == 'block_loop')
            if marker[1] == 0:
                raise ValueError('The fusion kernel requires a strand before the marked block.')
        except ValueError as exc:
            rejected[str(tangent)] = str(exc)
            continue

        length = len(word) - 1
        if length < bound:
            raise ArithmeticError('Projected crossing count disagrees with Morse compiler.')
        if length == bound:
            return result, dict(initial_letters=length, side_tangent=str(tangent),
                                admissible_direction_intervals=len(cells),
                                compiled_directions=len(tried), rejected=rejected)
    raise ValueError(f'No compatible view attained the {bound}-letter lower bound; '
                     f'rejected rotations: {rejected}')


def first_projection(expected, compile_candidate):
    """Use the ordinary projection if possible, then try certified side views in order."""
    rejected = {}
    for tangent in (None, *(F(1, 4 * 2**k) for k in range(16))):
        view = 'original' if tangent is None else str(tangent)
        try:
            diagram, word = compile_candidate(tangent)
            marker = next(event for event in word if event[0] == 'block_loop')
            edges = diagram['block_loop_certificate']['pierced_edges']
            if marker[1] == 0 or marker[2] != expected or not {(-1, 0), (-2, 0)}.issubset(edges):
                raise ValueError('The marked block is unsuitable for insertion.')
        except ValueError as exc:
            rejected[view] = str(exc)
            continue
        return diagram, dict(initial_letters=len(word)-1, side_tangent=None if tangent is None else view,
                             compiled_directions=len(rejected)+1, rejected=rejected)
    raise ValueError(f'No valid insertion cut in the attempted views: {rejected}')


def select_longitude(geometry, *, shortest=False):
    """Compile the longitude alone and locate the ribbon pair at its gamma cut."""
    polygon = geometry.polygon('U')
    first_closing_edge = len(geometry.u_certificate['construction']['radial_boundary']) - 1
    return select_longitude_projection(polygon, first_closing_edge, shortest=shortest)


def select_longitude_projection(polygon, first_closing_edge, *, shortest=False, include_event_heights=False):
    """Select a certified projection for a longitude polygon with a closing strand."""
    def compile_longitude(tangent):
        diagram = compile_morse([polygon], side_tangent=tangent, expected_disk_strands=4,
                                loop_slice=F(1,2), include_event_heights=include_event_heights)
        certificate = diagram['block_loop_certificate']
        edges = certificate['pierced_edges']
        # The closing strand is the helical part of the push-off about puncture 0.
        parallels = [i for i, (component, edge) in enumerate(edges)
                     if component == 0 and edge >= first_closing_edge]
        puncture = edges.index((-1,0))
        if len(parallels) != 1 or abs(parallels[0]-puncture) != 1:
            raise ValueError('The ribbon pair is not adjacent in this projection.')
        diagram['meridian_position'] = 1 + certificate['contiguous_indices'][min(puncture, parallels[0])]
        return diagram, diagram['instructions']

    if shortest:
        return select_projection(polygon, 4, compile_longitude)
    return first_projection(4, compile_longitude)



def select_slide(polygon, *, shortest=False):
    """Select an initial slide word with both punctures in the disk."""
    def compile_slide(tangent):
        diagram = compile_morse([polygon], side_tangent=tangent, loop_slice=F(1,2))
        return diagram, diagram['instructions']

    if shortest:
        return select_projection(polygon, 2, compile_slide)
    return first_projection(2, compile_slide)


def simplify_at_gamma(polygon, diagram, maximum_power, **options):
    """Keep the marked cut and restore both relative and projection framing."""
    result = simplify_preserving_cut(diagram['instructions'], **options)
    reference = writhe(as_curve(polygon))
    simplified_writhe = diagram['writhes'][0] - result['framing_shift']
    return dict(diagram=dict(instructions=result['instructions'], writhes=[simplified_writhe],
                             source_diagram=diagram), simplification=result,
                framing=reference-simplified_writhe, surface_writhe=reference,
                maximum_power=maximum_power)


def longitude_design(geometry, *, shortest=False, **options):
    """Prepare the shared longitude for symbolic evaluation or plotting."""
    geometry.check_binding()
    rank = (geometry.p+1)//2
    longitude, search = select_longitude(geometry, shortest=shortest)
    u = simplify_at_gamma(geometry.u, longitude, rank-1, **options)
    # A meridional turn crosses only the puncture. The push-off's self-writhe
    # in this diagram is unchanged. Restore each reference framing separately.
    reference = writhe(as_curve(geometry.v))
    v = dict(surface_writhe=reference, framing=reference-u['diagram']['writhes'][0],
             maximum_power=rank-1)
    design = dict(rank=rank, presentation=[geometry.p,geometry.m], designs={'U':u,'V':v},
                  transported_meridian={'position':longitude['meridian_position'],'sign':-1},
                  projection_search={'longitude':search})
    return design


def prepare(geometry, *, shortest=False):
    design = longitude_design(geometry, shortest=shortest)
    rank = design['rank']
    for side in ('left','right'):
        polygon = geometry.polygon(side)
        diagram, search = select_slide(polygon, shortest=shortest)
        design['designs'][side] = simplify_at_gamma(polygon, diagram, 2*rank-3)
        design['projection_search'][side] = search
    return design
