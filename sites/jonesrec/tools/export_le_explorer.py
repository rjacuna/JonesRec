"""Package Lê's certified box geometry and slide frames for the static atlas."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
from pathlib import Path
import sys

SITE = Path(__file__).resolve().parents[1]
ROOT = SITE.parents[1]
ASSETS = SITE / 'dist/assets'
sys.path[:0] = [str(ROOT), str(ROOT / 'twobridge')]

from basis_geometry import basis_polygon
from le_geometry import exact_geometry_data, knot as box_knot, peripheral
from slide_geometry import slide_with_certificate
from jonesrec._geometry import geometry
from jonesrec._receipts import DEFAULTS
from jonesrec.visualization._colors import slide_colors
from jonesrec.visualization.box._box_stills import _projection_layout
from jonesrec.visualization.slides._fusion_tree_word import render_source
from jonesrec.visualization.slides._slide_animation import _cells, _clip, _frontier_path


def write_script(path, assignment, data):
    path.write_text(assignment + json.dumps(data, separators=(',', ':'), ensure_ascii=True) + ';\n')


def stored_record(knot):
    if name := DEFAULTS.get(knot):
        return json.loads((ROOT / name).read_text())


def slide_relations(record):
    from quantum_longitude import Y

    rows = []
    source = record.get('matrix_source', {}).get('slide_rows', {})
    if record.get('schema') == 'six-three-partial-geometric-presentation-v1':
        source = {pivot['degree']: expression for pivot, expression in
                  zip(record['unit_pivots'], record['slide_relations'])}
    for degree, expression in sorted(source.items(), key=lambda pair: int(pair[0])):
        polynomial = Y(expression)
        normalized = polynomial / polynomial.leading_coefficient()
        terms = []
        for i, coefficient in reversed(list(enumerate(normalized.list()))):
            if not coefficient:
                continue
            denominator, = coefficient.denominator().dict().items()
            (shift, alpha_degree), scale = denominator
            if alpha_degree or abs(scale) != 1:
                raise ValueError(f'Slide row {degree} has a nonunit Laurent denominator.')
            coefficient_terms = []
            for (exponent, power), value in sorted(
                    coefficient.numerator().dict().items(), key=lambda term: term[0][::-1], reverse=True):
                value /= scale
                if value.denominator() != 1:
                    raise ValueError(f'Slide row {degree} has a nonintegral coefficient.')
                factors = ''.join(
                    symbol + (f'^{{{n}}}' if n != 1 else '')
                    for symbol, n in (('t', exponent-shift), (r'\alpha', power)) if n
                )
                sign = '-' if value < 0 else '+' if coefficient_terms else ''
                magnitude = '' if abs(value) == 1 and factors else str(abs(value))
                coefficient_terms.append(sign + magnitude + factors)
            if not i:
                if terms and not coefficient_terms[0].startswith('-'):
                    coefficient_terms[0] = '+' + coefficient_terms[0]
                terms.extend(coefficient_terms)
                continue
            gamma = r'\gamma' if i == 1 else rf'\gamma^{{{i}}}'
            if len(coefficient_terms) == 1:
                scalar = {'1': '', '-1': '-'}.get(coefficient_terms[0], coefficient_terms[0])
            else:
                scalar = r'\bigl(' + ''.join(coefficient_terms) + r'\bigr)'
            sign = '+' if terms and not scalar.startswith('-') else ''
            terms.append(sign + scalar + gamma)
        rows.append([int(degree), terms])
    return rows


def relations_for(knot, stored):
    if knot == '6_3':
        # The retained reconstruction has five complete slide rows.
        path = ROOT / 'aj/data/six_three_partial_geometric_presentation_7e50d333f1e3f255.json'
        return slide_relations(json.loads(path.read_text()))
    return slide_relations(stored) if stored else []


def slide_frames(cert):
    import numpy as np

    construction = cert['construction']
    cells, _ = _cells(construction)
    depth = float(Fraction(construction['push_depth']))
    frames = [construction['left_arc']]
    for t in np.linspace(1, 0, 25)[1:-1]:
        cuts = []
        for cell in cells:
            top, bottom = cell[:,4], cell[:,5]
            _, cut = _clip(cell, cell[:,1] - (bottom + t*(top-bottom)))
            if len(cut) == 2:
                cuts.append(cut)
        frames.append(_frontier_path(cuts, depth).round(9).tolist())
    frames.append(construction['right_arc'])
    return frames


def longitude_display(pair, polygon):
    """Use the notebook's spaced tracks for the rotatable longitude view."""
    import numpy as np

    core, _ = box_knot(*pair)
    longitude = [tuple(map(Fraction, p)) for p in polygon]
    patch = longitude[len(core)-1:] + longitude[:1]
    turns = (len(patch)-1)//4
    if turns and patch[1][1] < patch[0][1]:
        turns = -turns
    data = {'curves': {'plat': core, 'U': longitude},
            'patches': {'U': {'points': patch, 'radius': patch[0][0]-1, 'turns': turns}}}
    base, copy, base_z, copy_z, spacing, _, matrix = _projection_layout(data, 'U')
    paths = [(np.column_stack((path, depths)) @ matrix.T).round(9).tolist()
             for path, depths in ((base, base_z), (copy, copy_z))]
    return dict(knot=paths[0], longitude=paths[1], spacing=float(spacing))


def record_path(knot):
    return ASSETS / 'le' / (knot + '-explorer.js')


def insertion_cuts(knot, pair, views):
    from section24 import select_longitude_projection
    from side_insertion_cut import find_side_insertion_cut

    cuts = {}
    for side in ('longitude', 'left', 'right'):
        curve, = views[side]['curves']
        polygon = [tuple(map(Fraction, point)) for point in curve]
        try:
            if side == 'longitude':
                core, _ = box_knot(*pair)
                diagram, _ = select_longitude_projection(
                    polygon, len(core)-1, include_event_heights=True)
            else:
                diagram = find_side_insertion_cut([polygon], include_event_heights=True)
        except ValueError as exc:
            print(f'{knot} {side}: {exc}', file=sys.stderr)
            continue
        instructions = diagram['instructions']
        index, = (i for i, letter in enumerate(instructions) if letter[0] == 'block_loop')
        _, block_start, block_length = instructions[index]
        event_heights = list(map(Fraction, diagram['event_heights']))
        height = event_heights.pop(index)
        tangent = diagram.get('projection', {}).get('rotation_tangent')
        boundaries = [event_heights[0]-1, *event_heights, event_heights[-1]+1]
        cut_heights = [float((a+b)/2) for a, b in zip(boundaries, boundaries[1:])]
        cut_heights[index] = float(height)
        cuts[side] = dict(
            tangent=float(Fraction(tangent)) if tangent is not None else None,
            index=index, blockStart=block_start, blockLength=block_length,
            heights=cut_heights, instructions=instructions[:index] + instructions[index+1:],
        )
    return knot, cuts


def stored_insertion_cuts(item):
    knot, pair = item
    payload = record_path(knot).read_text().split('=', 1)[1]
    return insertion_cuts(knot, pair, json.loads(payload.strip().removesuffix(';'))['views'])


def export_insertion_cuts(pairs):
    with ProcessPoolExecutor(max_workers=4) as pool:
        cuts = dict(pool.map(stored_insertion_cuts, pairs.items()))
    write_script(ASSETS / 'le/insertion-cuts.js', 'window.JRLeInsertionCuts=', cuts)
    print(f'Exported {sum(map(len, cuts.values()))} certified insertion cuts.')


def add_longitude_display(item):
    knot, pair = item
    path = record_path(knot)
    assignment, payload = path.read_text().split('=', 1)
    record = json.loads(payload.strip().removesuffix(';'))
    record['longitudeDisplay'] = longitude_display(pair, record['views']['longitude']['curves'][0])
    write_script(path, assignment + '=', record)


def export_knot(knot):
    stored = stored_record(knot)
    pair = (stored['design']['geometry'] if stored else geometry(knot))['presentation']
    left, right, cert = slide_with_certificate(*pair, initial_width=Fraction(1, 10))
    palette = dict(slide_colors(), longitude='#16618e')
    disk = exact_geometry_data(basis_polygon(0))
    views = {}
    for key, curve in (('longitude', peripheral(*pair, 0)[0]), ('left', left), ('right', right)):
        views[key] = dict(options=dict(fixed=key, colors=palette),
                          curves=[exact_geometry_data(curve)], insertion_disk=disk,
                          inspectInsertion=False)
    value = dict(views=views, activeView='longitude', frames=slide_frames(cert),
                 connector=exact_geometry_data([left[-3], *cert['construction']['connector'], left[0]]),
                 relations=relations_for(knot, stored),
                 longitudeDisplay=longitude_display(pair, views['longitude']['curves'][0]))
    write_script(record_path(knot), f'window.JRLeRecords[{json.dumps(knot)}]=', value)
    return knot, pair


def main():
    if sys.argv[1:] == ['--insertion-cuts-only']:
        manifest = (ASSETS / 'le/presentations.js').read_text().split('=', 1)[1]
        export_insertion_cuts(json.loads(manifest.strip().removesuffix(';')))
        return
    if sys.argv[1:] == ['--relations-only']:
        for knot in DEFAULTS:
            path = record_path(knot)
            assignment, payload = path.read_text().split('=', 1)
            record = json.loads(payload.strip().removesuffix(';'))
            record['relations'] = relations_for(knot, stored_record(knot))
            write_script(path, assignment + '=', record)
        return
    if sys.argv[1:] == ['--longitude-only']:
        manifest = (ASSETS / 'le/presentations.js').read_text().split('=', 1)[1]
        pairs = json.loads(manifest.strip().removesuffix(';'))
        with ProcessPoolExecutor(max_workers=4) as pool:
            list(pool.map(add_longitude_display, pairs.items()))
        print(f'Updated the longitude display for {len(pairs)} records.')
        return
    rows = json.loads((ASSETS / 'table/index.js').read_text().split('=', 1)[1].strip().rstrip(';'))
    knots = [row['id'] for row in rows if row['twoBridge']]
    (ASSETS / 'le').mkdir(exist_ok=True)
    with ProcessPoolExecutor(max_workers=4) as pool:
        pairs = dict(pool.map(export_knot, knots))
    template = (ROOT / 'jonesrec/visualization/slides/slide_three_views.html').read_text()
    write_script(ASSETS / 'le/presentations.js', 'window.JRLePresentations=', pairs)
    write_script(ASSETS / 'le/explorer-template.js', 'window.JRLeTemplate=',
                 template.replace('FUSION_TREE_JS', render_source()))
    export_insertion_cuts(pairs)
    print(f'Exported {len(pairs)} Lê boxes, Morse projections, and slide animations.')


if __name__ == '__main__':
    main()
