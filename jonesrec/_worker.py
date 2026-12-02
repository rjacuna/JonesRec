"""Private JSON worker: legacy imports and global state stay outside notebooks."""
import hashlib
import json
from pathlib import Path
import runpy
import sys
import traceback

from ._backend import root, MissingDataError

ROOT = root()


def setup():
    sys.path[:0] = [str(ROOT/name) for name in ('twobridge', 'aj', 'skein')]


def engine():
    return runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))


def read_values(values):
    return {int(n): {int(e): int(c) for e,c in v.items()} for n,v in values.items()}


def jones(p):
    from sage.all import LaurentPolynomialRing, ZZ
    from recoupling import (R, plat_closure, framing_factor, qint, to_laurent)
    from modjones import markov_to_plat, plat_cup_plan, plat_writhe_general
    d=p['descriptor']; meta=p.get('presentation',{})
    if d['type']=='braid':
        word,strands,route=d['word'],d['strands'],'markov'
    elif d['type']=='two_bridge':
        from modjones import cont_frac_odd,plat_word
        word,strands,route=plat_word(cont_frac_odd(*d['presentation'])),4,'plat'
    elif meta.get('word'):
        word,strands,route=meta['word'],meta['strands'],meta['route']
    elif d['type']=='name':
        # The small-knot braids fix the same handedness as the Jones database.
        from annihilation_inputs import SMALL
        if d['name'] in SMALL:
            word = SMALL[d['name']][1]
        else:
            from pipeline import parse_spec
            link,_=parse_spec(d['specification'])
            if len(link.link_components)!=1: raise ValueError('The supplied diagram is a link, not a knot.')
            word=list(map(int,link.braid_word()))
        strands=max(map(abs,word),default=0)+1;route='markov'
    else:
        raise MissingDataError('Supply a diagram or more independent Jones values to evaluate this index.')
    N = p['index']
    color = N-1
    if route == 'plat':
        from knot_sum import plat_writhe
        writhe = plat_writhe(word, strands)
        value = plat_closure(word, strands, color)
    else:
        from mixed_fusion_tree import braid, cap, cup
        if route == 'markov':
            converted = markov_to_plat(word, strands)
            bottom, top, writhe = converted['bottom'], converted['top'], converted['writhe']
            strands *= 2
        elif route == 'plat2b':
            def pairs(values):
                return values if values and isinstance(values[0], list) else list(zip(values[::2], values[1::2]))
            bottom, top = pairs(meta['plat_bottom']), pairs(meta['plat_top'])
            writhe = plat_writhe_general(word, bottom, top, strands)
        else:
            raise MissingDataError(f'No fusion evaluator for the {route} presentation.')
        colors, vector = (), {(): R(1)}
        for position in reversed(plat_cup_plan(bottom, strands)):
            colors, vector = cup(colors, vector, position, color)
        colors, vector = braid(colors, vector, word)
        for position in plat_cup_plan(top, strands):
            colors, vector = cap(colors, vector, position)
        value = vector.get((), R(0))
    polynomial=to_laurent((-1)**color*value*framing_factor(color,writhe)/qint(N))
    if any(int(e)%4 for e in polynomial.dict()): raise ValueError('Jones value does not descend to q=A^-4.')
    ring=LaurentPolynomialRing(ZZ,'q')
    result=ring({-int(e)//4:int(c) for e,c in polynomial.dict().items()})
    return {str(e):int(c) for e,c in result.dict().items()}


def identify_jones_formula(p):
    """Identify the formula for a supplied diagram or an unlisted name."""
    import re
    from jonesrec._jones_evaluation import closed_form, presentations, takata_parameters
    from pipeline import identify, parse_spec
    import snappy  # registers the exterior constructor for spherogram links
    from spherogram import Link

    d = p['descriptor']
    try:
        if d['type']=='braid':
            link = Link(braid_closure=d['word'])
        else:
            link, _ = parse_spec(d['specification'])
    except ValueError:
        return None
    if len(link.link_components)!=1:
        return None
    spec = None
    pair = link.exterior().is_two_bridge()
    if pair:
        m, l = map(int, pair)
        m %= l
        spec = takata_parameters(l, m if m%2 else l-m, 1)
    else:
        try:
            known, _ = identify(link.PD_code())
        except ValueError:
            return None
        if known is not None:
            name = known.name.removeprefix('K')
            spec = presentations().get(name)
            if spec is None:
                match = re.fullmatch(r'torus knot T\((\d+),(\d+)\)',
                                     str(known[known.items.geometric_type]))
                if match:
                    s, t = map(int, match.groups())
                    spec = dict(method='torus', s=s, t=t)
    if spec is None:
        return None
    if p.get('independent_j2') is not None:
        actual = {int(e):int(c) for e,c in p['independent_j2'].items()}
    else:
        actual = {int(e):int(c) for e,c in link.jones_polynomial(new_convention=False).dict().items()}
    candidate = closed_form(2,spec)
    if candidate == actual:
        return spec, 1
    if {-i:c for i,c in candidate.items()} == actual:
        return spec, -1
    return None


def habiro(p):
    from qholo import habiro_C_exact
    values=read_values(p['values'])
    if sorted(values)!=list(range(1,len(values)+1)): raise ValueError('Habiro inversion requires consecutive J(1),...,J(N).')
    return habiro_C_exact([values[n] for n in range(1,len(values)+1)])


def _geometry(p, e):
    supplied=p['supplied'].get('peripheral')
    if supplied and supplied.get('geometry'):
        return supplied['geometry']
    d=p['descriptor']
    if d['type']=='two_bridge':
        return {'knot':d['name'],'presentation':d['presentation'],
                'geometry_scope':'user-supplied two-bridge presentation'}
    if d['type']=='name':
        from pipeline import parse_spec
        link,_=parse_spec(d['specification'])
        return e['geometry'](d['name'],link=link)
    if d['type']=='braid':
        import snappy
        return e['geometry'](d['name'],link=snappy.Link(braid_closure=d['word']))
    raise MissingDataError('Supply peripheral matrices with their geometry record for this knot.')


def two_bridge_status(p):
    """Use the same recognizer and torus-knot fallback as the box constructor."""
    from pipeline import parse_spec
    link,_=parse_spec(p['descriptor']['specification'])
    if len(link.link_components)!=1:
        raise ValueError('The supplied diagram is a link, not a knot.')
    try:
        geo=engine()['geometry'](p['descriptor']['name'],link=link)
    except ValueError as exc:
        if str(exc)!='automatic geometry currently requires a two-bridge knot or a two-strand torus braid':
            raise
        return {'two_bridge':False}
    return {'two_bridge':True,'method':geo['method']}


def _honest_j2(p):
    import sqlite3
    from jonesrec._algebra import wire_laurent,laurent
    if p.get('independent_j2') is not None:
        return {int(e):int(c) for e,c in p['independent_j2'].items()}
    if p['descriptor']['type']=='name' and Path(p['database']).is_file():
        with sqlite3.connect(Path(p['database']).as_uri()+'?mode=ro',uri=True) as db:
            row=db.execute('SELECT value FROM honest WHERE knot=? AND n=2',(p['descriptor']['name'],)).fetchone()
        if row:return {int(e):int(c) for e,c in wire_laurent(laurent(row[0])).items()}
    return {int(e):int(c) for e,c in jones(dict(p,index=2)).items()}


def slide_ribbon(p):
    from fractions import Fraction
    from slide_geometry import slide_with_certificate
    from basis_geometry import basis_polygon
    from le_geometry import exact_geometry_data, knot
    import numpy as np
    from jonesrec.visualization.box._pipe_stills import clearance_radius

    width = Fraction(1, 10)
    requested = .014
    best_radius = 0.
    # Narrow the display ribbon if its return bends crowd the opposite edge.
    # Keep the best certified candidate when a tight presentation limits scale.
    while True:
        left, right, cert = slide_with_certificate(*p['presentation'], initial_width=width)
        arcs = [left[:-2], right[:-2], left[-3:] + left[:1]]
        paths = [(np.array(arc, dtype=float), None) for arc in arcs]
        radius = clearance_radius(paths, requested)
        if radius > best_radius:
            best_radius = radius
            best = dict(cert['construction'], pipe_radius=radius, ribbon_width=cert['width'])
        width = Fraction(cert['width']) * 3/4
        if radius >= requested or float(width) <= 2*best_radius:
            # knot() orders its vertices along u from U to U′, then v in reverse.
            vertices, _ = knot(*p['presentation'])
            join = vertices.index((5, 1, 1))
            best['knot_u'] = exact_geometry_data(vertices[:join+1])
            best['knot_complement'] = exact_geometry_data(vertices[join:] + vertices[:1])
            best['gamma'] = exact_geometry_data(basis_polygon(0))
            return best


def slide_side_morse(p):
    from slide_geometry import slide
    from side_insertion_cut import find_side_insertion_cut
    if p['side'] not in ('left','right'):
        raise ValueError('side must be left or right')
    curve = slide(*map(int,p['presentation']))[0 if p['side']=='left' else 1]
    return find_side_insertion_cut([curve])


def slide_view_morse(p):
    from fractions import Fraction as F
    from punctured_fusion import compile_morse

    record = p['record']
    camera = record.get('cut_camera', record['camera'])
    direction = [(F(str(x))-F(str(y)))/F(str(scale)) for x,y,scale in
                 zip(camera['position'], camera['target'], camera['aspect'])]
    dx, dy, dz = direction
    if not dy or abs(dy) < max(map(abs, direction))/1000000:
        raise ValueError('Rotate the box so the two vertical strands project separately.')
    curves = [[tuple(map(F, point)) for point in curve] for curve in record['curves']]
    diagram = compile_morse(curves, horizontal_shear=-dx/dy, height_y_shear=-dz/dy,
                            cut_height=F(str(record['cut_height'])))
    index = diagram['cut']['index']
    diagram['left'] = diagram['instructions'][:index]
    diagram['right'] = diagram['instructions'][index:]
    return diagram


def diagram_geometry(p):
    """Coordinates only: use production constructors without evaluating matrices."""
    from le_geometry import knot,peripheral_with_certificate,exact_geometry_data
    from basis_geometry import basis_polygon
    geo=p.get('geometry')
    if geo is None:
        receipt=p.get('receipt')
        if not receipt and p['descriptor']['type']=='name':
            from ._receipts import DEFAULTS
            name=p['descriptor']['name']
            if name in DEFAULTS:receipt=ROOT/DEFAULTS[name]
        if receipt:
            geo=json.loads(Path(receipt).read_text())['design']['geometry']
        else:geo=_geometry(p,engine())
    a,b=map(int,geo['presentation'])
    core,_=knot(a,b)
    curves={'plat':core};patches={}
    for side,slope in (('U',0),('V',1)):
        curve,_,certificate=peripheral_with_certificate(core,slope)
        curves[side]=curve
        construction=certificate['construction']
        patches[side]={'points':[construction['bottom'],*construction['helix_interior'],construction['top']],
                       'turns':certificate['meridional_turns'],'slope':slope,
                       'radius':construction['radius']}
    from jonesrec.visualization.planar._strand_geometry import marked_peripheral_geometry
    return marked_peripheral_geometry(exact_geometry_data({'schema':'jonesrec.pl-diagrams.v1',
        'knot':p['descriptor']['name'],'presentation':[a,b], 'curves':curves,
        'patches':patches,'basis':[basis_polygon(i) for i in range(p['basis'])]}))


def grid_geometry(p):
    from jonesrec.visualization.planar._grid_diagrams import construct
    import GridPythonModule as G
    name=p['descriptor']['name'];grid=G.load_knot(name)
    expected=_honest_j2(p)
    def sample(grid):
        word=list(map(int,G.convert_to_braid(grid)))
        value=jones(dict(p,descriptor={'type':'braid','word':word,
                                      'strands':max(map(abs,word))+1},index=2))
        return {int(e):int(c) for e,c in value.items()}
    mirror=False
    if sample(grid)!=expected:
        if sample(G.mirror_grid(grid))!=expected:
            raise ValueError('GridPyM knot convention does not match the independent Jones value.')
        mirror=True
    result=construct(name,mirror=mirror)
    result['independent_j2']=expected
    return result


def peripheral_connectivity(p):
    """Compile the geometric insertion without simplifying its crossing graph."""
    from fractions import Fraction
    import graph_bracket as G
    from le_geometry import as_curve
    from basis_geometry import basis
    from figure_eight_fused_residual import diagram_record
    data=p['geometry'];side=p['side']
    if side not in ('U','V'):raise ValueError('Unknown peripheral insertion.')
    points=[tuple(Fraction(v) for v in point) for point in data['curves'][side]]
    curves=[as_curve(points)]+basis(len(data['basis']))
    roles=[side]+[f'basis:{i}' for i in range(len(data['basis']))]
    segment_roles=data.get('segment_roles',{}).get(side)
    colored=None if segment_roles is None else [segment_roles]+[[role]*len(c.v) for role,c in zip(roles[1:],curves[1:])]
    edges,loops=G.from_curves(curves,component_roles=roles,segment_roles=colored)
    if colored is not None:
        edges.strand_coloring['base_roles']=data.get('meridian_marking',{}).get('base_roles',{})
    visible=set(edges.roles.values())
    return {'edges':[[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(edges.items())],
            'loops':[list(w) for w in loops], 'factor':[[0,0,0,0,1]],
            'order':G.crossing_order(edges,beam_width=50),
            'original_crossings':len(edges)//4,'contracted_crossings':len(edges)//4,
            **G.component_data(edges),'loop_roles':[role for role in roles if role not in visible],
            'design':{'schema':'jonesrec.peripheral-connectivity.v1','side':side,
                      'basis_power':len(data['basis']),'geometry':diagram_record(curves)}}


def peripheral_split(p):
    """Read the same single-curve Morse word that feeds the symbolic halves."""
    from fusion_certification import prepared_design
    data=p['geometry'];side=p['side'];name=data['knot']
    design,origin,_=prepared_design(name,{'presentation':data['presentation']},
                                    enhance=p.get('enhanced',True))
    result=design['designs'][side]
    return dict(result,side=side,origin=origin)


def enhance_connectivity(p):
    """Run the same preparation and plan selection as production."""
    import u_laurent_engine as U
    from enhanced_certification import select_plan
    from skein_store import digest
    source=p['spec']
    prepared=U.prepare_connectivity(source,r3=200,beam=50)
    plan=select_plan(prepared)
    return {'spec':plan['selected_spec'],'enhancement':{
        'source_sha256':digest(source),'source_spec':source,
        'prepared_spec':prepared,'production_plan':plan,
        'envelope_certificate':plan['envelope_certificate']}}


def enhance_tangle(p):
    from relative_tangle import enhance
    return enhance(p['spec'], movable=p.get('movable'), max_states=p.get('max_states', 3113),
                   max_extra_crossings=p.get('max_extra_crossings', 2), pickup=p.get('pickup', True))


def longitude_insertion_word(p):
    from jonesrec._geometry import geometry
    from production_geometry import ProductionGeometry
    from section24 import select_longitude
    record = _geometry(p, {'geometry': geometry})
    diagram, _ = select_longitude(ProductionGeometry.construct(*record['presentation']))
    return {'instructions': diagram['instructions'],
            'cut': diagram['block_loop_certificate'],
            'meridian_position': diagram['meridian_position']}


def morse_fusion_moments(p):
    from u_moment_engine import evaluate
    word = p['instructions']
    if sum(event[0]=='block_loop' for event in word) != 1:
        raise ValueError('Fusion moments require exactly one marked insertion cut.')
    diagram = {'instructions': word, 'original_bracket_writhe': p['framing_shift'],
               'writhes': [0], 'peak_objects': None}
    moments, _ = evaluate(diagram, p['color'], p['channel']//2, method='bilinear')
    return {int(e): str(c) for e, c in moments.dict().items()}


def simplify_morse_tangle(p):
    from tangle_words import simplify, simplify_preserving_cut
    if p.get('preserve_cut'):
        return simplify_preserving_cut(p['word'],max_states=p.get('max_states',3113),
            max_extra_crossings=p.get('max_extra_crossings',2),pickup=p.get('pickup',True))
    return simplify(p['word'],p.get('start',0),p.get('stop'),
        max_states=p.get('max_states',3113),max_extra_crossings=p.get('max_extra_crossings',2),
        pickup=p.get('pickup',True))


def enhance_peripheral_family(p):
    from production_geometry import ProductionGeometry
    from section24 import longitude_design
    geometry = ProductionGeometry.construct(*p['presentation'])
    options = {k:p[k] for k in ('max_states','max_extra_crossings','pickup') if k in p}
    design = longitude_design(geometry, **options)
    u = design['designs']['U']
    cut = u['simplification']['cut']
    word = u['diagram']['instructions']
    left, gamma, right = word[:cut], word[cut], word[cut+1:]
    meridian = design['transported_meridian']
    twist = [['crossing', meridian['position'], meridian['sign']]] * 2
    # Draw the full twist only when exhibiting the slope-one word.
    design['designs']['V']['diagram'] = dict(u['diagram'], instructions=left+twist+[gamma]+right)
    design['cutouts'] = dict(common_prefix=left, common_middle=[], gamma=gamma, common_right=right,
                             meridian=twist, simplification=u['simplification'])
    return design


def import_diagram_family(p):
    from .import_diagrams import _import_stored_family
    return _import_stored_family(p['source'],p['database'])


def production_grid(p):
    from jonesrec.visualization.planar._production_grid import construct
    return construct(diagram_geometry(p))


def knot_presentation(p):
    """Return a standard PD or the explicit pairings consumed by the Jones engine."""
    from modjones import cont_frac_odd,plat_word,markov_to_plat,plat_traverse
    import spherogram
    d=p['descriptor'];meta=p.get('presentation',{})
    if d['type']=='braid':
        link=spherogram.Link(braid_closure=d['word'])
    elif d['type']=='two_bridge':
        link=spherogram.RationalTangle(*d['presentation']).numerator_closure()
    elif d['type']=='name':
        from pipeline import parse_spec
        link,_=parse_spec(d['specification'])
    else:
        raise MissingDataError('Supply a knot diagram to draw its presentation.')
    if len(link.link_components)!=1:
        raise ValueError('The supplied diagram has more than one component.')

    def values(word,strands,route):
        descriptor={'type':'braid','word':word,'strands':strands}
        if route=='plat':
            descriptor={'type':'name','name':d['name']}
        payload=dict(p,descriptor=descriptor,index=2,
                     presentation={'word':word,'strands':strands,'route':route})
        return {int(e):int(c) for e,c in jones(payload).items()}

    if p['drawing']=='standard':
        # Named catalogues can choose the opposite mirror from the stored
        # Jones convention. Explicit diagrams keep their supplied handedness.
        mirrored=False
        if d['type'] in ('name','two_bridge'):
            expected=_honest_j2(p)
            word=list(map(int,link.braid_word()))
            strands=max(map(abs,word),default=0)+1
            if values(word,strands,'markov')!=expected:
                if values([-x for x in word],strands,'markov')!=expected:
                    raise ValueError('Standard diagram does not match the Jones convention.')
                link=link.mirror();mirrored=True
        return {'kind':'standard','pd':link.PD_code(),'mirror':mirrored}

    if meta.get('word') and meta.get('route') in ('plat','markov'):
        word=list(map(int,meta['word']));strands=int(meta['strands']);route=meta['route']
        source='stored Jones presentation'
    elif d['type']=='two_bridge':
        word=plat_word(cont_frac_odd(*d['presentation']));strands=4;route='plat'
        source='two-bridge continued fraction'
    else:
        # The engine's standard Markov-to-plat conversion also covers knots
        # which are not two-bridge, without imposing a four-strand closure.
        word=list(map(int,link.braid_word()));strands=max(map(abs,word),default=0)+1
        route='markov';source='braid closure converted to nested plat'
        if d['type']=='name':
            expected=_honest_j2(p)
            if values(word,strands,route)!=expected:
                if values([-x for x in word],strands,route)!=expected:
                    raise ValueError('Plat diagram does not match the Jones convention.')
                word=[-x for x in word]
    if route=='plat':
        bottom=top=[[i,i+1] for i in range(1,strands,2)]
    else:
        converted=markov_to_plat(word,strands)
        bottom,top=converted['bottom'],converted['top'];strands*=2
    if plat_traverse(word,bottom,top,strands)[0]!=1:
        raise ValueError('The Jones closure pairings do not form a knot.')
    return {'kind':'plat','word':word,'strands':strands,'bottom':bottom,'top':top,
            'source':source,'jones_route':route}


def _source(p, e):
    from jonesrec._algebra import matrix
    supplied=p['supplied'].get('peripheral')
    receipt=None
    if p.get('receipt'):
        receipt=json.loads(Path(p['receipt']).read_text())
    elif not supplied and p['descriptor']['type']=='name' and not p.get('rebuild') and p.get('construction')!='section24':
        from jonesrec._receipts import DEFAULTS
        name=p['descriptor']['name']
        if name in DEFAULTS: receipt=json.loads((ROOT/DEFAULTS[name]).read_text())
    if receipt is not None:
        geo=receipt['design']['geometry']
        if geo['knot']!=p['descriptor']['name']: raise ValueError('Receipt and knot identities differ.')
        source=receipt['matrix_source']
        from skein_store import digest
        if digest(source)!=receipt['design']['matrix_sha256']:
            raise ValueError('Receipt matrix digest mismatch.')
        honest=dict(receipt['design']['calibration']['honest_J2'])
        if p.get('independent_j2') is not None and honest != _honest_j2(p):
            raise ValueError('The receipt framing/handedness differs from this knot\'s independent J(2).')
        calibrated=receipt['design']['calibration']
        hand=('mirror' if calibrated['mirror'] else 'plain') if 'explicit' in calibrated.get('justification','') else None
    else:
        geo=_geometry(p,e); honest=_honest_j2(p); hand=None
        if supplied: source=supplied.get('source',supplied)
        else:
            from fusion_certification import construct
            source=construct(p['descriptor']['name'],Path(p['workspace'])/'fusion',geo,
                             workers=p.get('workers',1),construction=p.get('construction','default'), projection=p.get('projection','first'))
    # Parse all caller/file expressions using the restricted reader before
    # passing canonical strings to the legacy ring constructors.
    source=dict(source)
    for side in ('U','V'):
        source[side]=[[str(c) for c in row] for row in matrix(source[side]).rows()]
    rank=len(source['U'])
    if not rank or len(source['V'])!=rank or any(len(row)!=rank for side in ('U','V') for row in source[side]):
        raise ValueError('U and V must be nonempty square matrices of the same dimension.')
    return source,geo,honest,hand


def _compute_peripheral(p):
    from jonesrec._algebra import matrix
    if p.get('recovery')=='Q':
        from jonesrec._geometry import geometry
        from q_peripheral import forward_action,calibrate
        source,geo,honest,hand=_source(p,{'geometry':geometry})
        mirror,calibration=calibrate(source['U'],honest,geo,hand)
        forward=forward_action(source,mirror=mirror)
        return {'source':source,'geometry':geo,'calibration':dict(calibration,mirror=mirror),
                'forward_action':[[str(c) for c in row] for row in forward.rows()],
                'coefficient_field':'Q(q,Q)','basis_change':'gamma^j -> t^(2j) gamma^j',
                'recovery':'Q'}
    e=engine()
    source,geo,honest,hand=_source(p,e)
    from parallel_backend import parallel
    with parallel(1,['exact-checks']):
        forward,calibration=e['forward'](source,geo['knot'],honest,geo,hand)
    result={'source':source,'geometry':geo,'calibration':calibration,
            'forward_action':[[str(c) for c in row] for row in forward.rows()]}
    # Import completed exact relations with their source receipt, rather than
    # solving the same symbolic cyclic system again. Uncertified DB guesses
    # are never used here.
    receipt=p.get('receipt')
    if receipt is None and p['descriptor']['type']=='name' and not p.get('rebuild') and p.get('construction')!='section24':
        from jonesrec._receipts import DEFAULTS
        name=p['descriptor']['name']
        if name in DEFAULTS:receipt=ROOT/DEFAULTS[name]
    if receipt:
        raw=Path(receipt).read_bytes();proof=json.loads(raw)
        if (proof.get('stored_A_in_Ann_J') is True and proof.get('residual')==['0']*forward.nrows()
            and proof.get('forward_action') is not None
            and matrix(proof['forward_action'],peripheral=True)==forward):
            from quantum_longitude import FM
            record=proof['design']['stored_A'];e['validate_operator'](record)
            terms=[{} for _ in range(record['order']+1)]
            for b,j,power,c in record['coefficients']:
                key=(-4*(power-j),2*j)
                terms[b][key]=terms[b].get(key,0)+c
            mapped=list(map(e['laurent_sum'],terms))
            if mapped != list(map(FM,proof.get('operator_coefficients',[]))):
                raise ValueError('Saved peripheral relation coefficient binding mismatch.')
            result['completed_J_relation']={'record':proof['design']['stored_A'],
                'receipt_sha256':hashlib.sha256(raw).hexdigest(),
                'derivation':'completed exact empty-skein relation for these matrices'}
    return result


def peripheral(p):
    from jonesrec._cache import ArtifactCache,matrix_binding,digest
    binding=matrix_binding(p)
    if p.get('rebuild'):binding={**binding,'rebuild':True}
    def compute():
        result=_compute_peripheral(p);result['artifact_key']=digest(binding)
        return result
    return ArtifactCache(p['operator_db']).compute('UV',binding,compute)


def _compute_peripheral_operator(p):
    if p.get('recovery')=='Q':
        from sage.all import matrix as sage_matrix
        from jonesrec._algebra import rings,read_coefficient
        from q_peripheral import cyclic_relation
        data=p['matrices']
        action=sage_matrix(rings()[0],[[read_coefficient(c) for c in row]
                                      for row in data['forward_action']])
        coefficients,_=cyclic_relation(action)
        return {'coefficients':list(map(str,coefficients)),
                'derivation':'direct Q recovery from U,V and exact empty-skein dependence',
                'recovery':'Q','coefficient_field':'Q(q,Q)',
                'basis_change':data['basis_change']}
    from jonesrec._algebra import matrix,rings
    from figure_eight_pipeline import cyclic_relation
    from quantum_longitude import FM,tm,M
    from sage.all import PolynomialRing,QQ,lcm
    data=p['matrices']; E=matrix(data['forward_action'],peripheral=True)
    selected=p.get('operator_class','A')
    if selected=='H':return cyclotomic_peripheral_operator(p)
    if data.get('completed_J_relation'):
        from jonesrec.api import Operator
        proof=data['completed_J_relation']
        operator=Operator.from_record(proof['record'])
        return {'coefficients':list(map(str,operator._coefficients)),
                'derivation':proof['derivation'],'receipt_sha256':proof['receipt_sha256']}
    coefficients,_=cyclic_relation(E)
    field,q,Q,_=rings()
    B=PolynomialRing(QQ,names=('t','M'));tt,mm=B.gens();BF=B.fraction_field()
    def descend(value):
        common=lcm([a.denominator() for part in (value.numerator(),value.denominator()) for a in part.list()])
        def bivariate(part):
            return sum((B(c)*tt**i*mm**j for i,a in enumerate(part.list())
                        for j,c in (a*common).numerator().dict().items()),B(0))
        rational=BF(bivariate(value.numerator()))/BF(bivariate(value.denominator()))
        if not rational:return field(0)
        num,den=rational.numerator(),rational.denominator()
        na,nb=next(iter(num.dict()));da,db=next(iter(den.dict()))
        def convert(poly,a,b):
            if any((i-a)%4 or (j-b)%2 for i,j in poly.dict()):
                raise ValueError('Peripheral relation does not descend to rational q,Q coefficients.')
            return sum((field(c)*q**((j-b)//2-(i-a)//4)*Q**((j-b)//2)
                        for (i,j),c in poly.dict().items()),field(0))
        if (na-da)%4 or (nb-db)%2: raise ValueError('Peripheral coefficient has a nontrivial framing character.')
        result=q**((nb-db)//2-(na-da)//4)*Q**((nb-db)//2)*convert(num,na,nb)/convert(den,da,db)
        # Independent round trip in the source coefficient field.
        def restore(poly):
            return sum((FM(c)*tm**(-4*int(i)+4*int(j))*M**(2*int(j))
                        for (i,j),c in poly.dict().items()),FM(0))
        if restore(result.numerator())/restore(result.denominator())!=value:
            raise ArithmeticError('Peripheral coefficient round trip failed.')
        return result
    internal=list(map(descend,coefficients))
    # Return the public J(N) coordinate, Q=q^N, rather than the stored q^(N-1).
    public=[field(c.numerator()(q,Q/q))/field(c.denominator()(q,Q/q)) for c in internal]
    return {'coefficients':list(map(str,public))}


def peripheral_operator(p):
    from jonesrec._cache import ArtifactCache,operator_binding
    selected=p.get('operator_class','A')
    return ArtifactCache(p['operator_db']).compute('P_J' if selected=='A' else 'P_C',
        operator_binding(p),lambda:_compute_peripheral_operator(p))


def cyclotomic_peripheral_operator(p):
    """Eliminate the U-only inverse-Newton forward trace, not a guessed H."""
    from annihilation_inputs import convert_trace
    from annihilation_trace import ForwardTrace
    from skein_store import Store,digest
    from sage.all import PolynomialRing,QQ
    from parallel_backend import parallel
    from jonesrec._algebra import rings
    data=p['matrices'];mirror=data['calibration']['mirror']
    U=convert_trace(data['source']['U'],mirror)
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();delta=-t**2-t**-2
    initial=[str(delta**i) for i in range(len(U))]
    system=ForwardTrace(U,initial);system.verify_transition()
    directory=Path(p['workspace']);directory.mkdir(parents=True,exist_ok=True)
    store=Store(directory/'peripheral-trace.sqlite')
    task=digest({'schema':'native-P_C-v1','U':U,'initial':initial})
    with parallel(1,['ore-updates','ore-products']):
        relation=system.left_multiple([system.K(1)],store,task)
        if system.observe(relation):raise ArithmeticError('P_C trace observation is nonzero.')
    # q=t^-4 and Q=s; check descent of the entire exact scalar relation.
    field,q,Q,_=rings()
    def descend(c):
        c=system.K(c)
        if not c:return field(0)
        numerator,denominator=c.numerator(),c.denominator()
        a=next(iter(numerator.dict()))[0];b=next(iter(denominator.dict()))[0]
        if (a-b)%4:raise ValueError('P_C coefficient has a nontrivial t framing character.')
        def sub(poly,offset):
            if any((i-offset)%4 for i,j in poly.dict()):raise ValueError('P_C does not descend to q=t^-4.')
            return sum((field(v)*q**(-(int(i)-offset)//4)*Q**int(j) for (i,j),v in poly.dict().items()),field(0))
        result=q**(-(a-b)//4)*sub(numerator,a)/sub(denominator,b)
        def restore(poly):
            return sum((system.K(v)*system.t**(-4*int(i))*system.s**int(j) for (i,j),v in poly.dict().items()),system.K(0))
        if restore(result.numerator())/restore(result.denominator())!=c:raise ArithmeticError('P_C descent round trip failed.')
        return result
    coefficients=list(map(descend,relation))
    return {'coefficients':list(map(str,coefficients)),
            'derivation':'exact inverse-Newton trace observation dependence','trace_dimension':system.n}


def guess(p):
    from ._guess import run
    return run(p)


def _persist(p, value, label):
    from skein_store import canonical
    directory=Path(p['workspace']);directory.mkdir(parents=True,exist_ok=True)
    content=canonical(value)+'\n'; digest=hashlib.sha256(content.encode()).hexdigest()
    path=directory/(label+'_'+digest[:16]+'.json')
    if path.exists() and path.read_text()!=content:raise ValueError('Immutable certificate conflict.')
    try:
        with path.open('x') as stream: stream.write(content)
    except FileExistsError:
        if path.read_text()!=content: raise ValueError('Immutable certificate conflict.')
    return str(path)


def annihilation(p):
    from skein_store import Store,digest
    from parallel_backend import parallel
    record=p['record']; directory=Path(p['workspace']);directory.mkdir(parents=True,exist_ok=True)
    store=Store(directory/'certificates.sqlite')
    if p['operator_class']=='A':
        e=engine();source,geo,honest,hand=_source(p,e)
        with parallel(1,['exact-checks']):
            E,cal=e['forward'](source,geo['knot'],honest,geo,hand)
            task=digest({'source':source,'operator':record,'calibration':cal})
            try:checked=e['check'](E,record,store,task)
            except ValueError as exc:
                if 'does not annihilate empty' not in str(exc):raise
                return {'kind':'Annihilation','status':'rejected','scope':'Exact peripheral action on the empty skein.',
                        'reason':str(exc),'operator_class':'A'}
        data={**checked,'design':{'stored_A':record,'geometry':geo,'calibration':cal,
              'matrix_sha256':digest(source)},'matrix_source':source,
              'forward_action':[[str(c) for c in row] for row in E.rows()]}
    else:
        from annihilation_inputs import convert_trace
        from certify_stored_annihilation import certify_h
        d=p['descriptor']
        trace=p['supplied'].get('trace')
        if trace is None:
            from sage.all import PolynomialRing,QQ
            from annihilation_trace import ForwardTrace
            e=engine();source,geo,honest,hand=_source(p,e)
            T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();delta=-t**2-t**-2
            initial=[str(delta**i) for i in range(len(source['U']))]
            expected=sum(T(c)*t**(-4*int(i)) for i,c in honest.items())
            matches=[]
            for mirror in (False,True):
                U=convert_trace(source['U'],mirror)
                system=ForwardTrace(U,initial);prefix=system.prefix(2);q=t**-4
                if prefix[0][0]+(q**2+q**-2-q-q**-1)*prefix[1][0]==expected:
                    matches.append((mirror,U))
            if not matches:raise ValueError('U trace does not match independent J(2).')
            mirror,U=matches[0]
            trace={'knot':d['name'],'U_polynomial_in_z':U,'initial':initial,
                   'mirror':mirror,'q':'t^-4'}
        _,_,data=certify_h(trace,record,store,digest({'trace':trace,'operator':record}))
    path=_persist(p,data,'annihilation')
    return {'kind':'Annihilation','status':'certified','operator_class':p['operator_class'],
            'scope':'Exact algebra for the supplied geometric input; geometric identification is the admitted boundary. Python execution is not a Lean kernel check.',
            'path':path,'lean_checked':False,'certificate':data}


def minimality(p):
    from minimality.algebra import from_stored,decode_op
    from minimality.numeric import run as numeric_run
    from minimality.inputs import conditional_result
    from minimality.sequence import K,qu
    from minimality.storage import Store,digest
    from jonesrec.api import Operator
    record=p['record']
    if p['assume_annihilation']:
        ann={'verified':False,'assumed':True,'valid_from':0,'scope':'Explicitly assumed annihilation.'}
    else:
        proof=annihilation(p)
        if not proof['status']=='certified':return proof
        ann={'verified':True,'valid_from':0,'scope':proof['scope'],'path':proof['path']}
    if p.get('generic_sequence'):
        from jonesrec._algebra import read_expression
        anchors={int(n):K(read_expression(value,{'q':qu},K)) for n,value in p['values'].items()}
    else:
        anchors={n:K(sum(K(c)*qu**e for e,c in value.items())) for n,value in read_values(p['values']).items()}
    binding={'knot':p['descriptor']['name'],'stored_operator':record,'operator_class':p['operator_class'],
             'sha256':digest(record)}
    P=from_stored(record);mode=p['backend']
    if mode not in ('auto','ore-specialized','qhyper'):raise ValueError('Unknown minimality backend.')
    result=None
    if mode in ('auto','ore-specialized'):
        result=numeric_run(P,anchors,ann,binding,p['specialization'])
    if result is None or (result['status']!='minimal' and mode=='auto'):
        from minimality.pipeline import run
        from minimality.qhyper import QHyper
        with QHyper() as worker:
            result=run(P,anchors,ann,binding,worker,Store(Path(p['workspace'])/'minimality.sqlite'),p.get('max_degree'))
    result=conditional_result(result)
    if p.get('generic_sequence') and result['annihilation'].get('assumed'):
        result['checking_scope']=('Conditional on the supplied operator annihilating the supplied '
                                  'sequence for all indices from '+str(p['index_start'])+
                                  '; exact operator-sequence minimality algebra.')
    final=result.get('final_operator')
    final_record=record if final is None else Operator(decode_op(final),operator_class='H')._record()[0]
    # decode_op is in stored coordinates; do not apply the public A shift twice.
    status={'minimal':'certified','conditional-minimal':'conditional'}.get(result['status'],result['status'])
    output={'kind':'Minimality','status':status,'scope':result['checking_scope'],
            'operator_class':p['operator_class'],'final_operator':final_record,
            'path':_persist(p,result,'minimality'),'certificate':result,'lean_checked':False}
    if p.get('generic_sequence'):
        from jonesrec._algebra import rings
        field,q,Q,_=rings()
        normalized=Operator.from_record(final_record,operator_class='H')
        output['public_coefficients']=[str(field(a.numerator()(q,q**(-p['index_start'])*Q))/
                                          field(a.denominator()(q,q**(-p['index_start'])*Q)))
                                       for a in normalized._coefficients]
        output['index_start']=p['index_start']
        output['sequence_name']=p['descriptor']['name']
    return output


def main():
    request,response=map(Path,sys.argv[1:])
    try:
        setup();data=json.loads(request.read_text())
        from jonesrec.visualization.slides._slide_three_views import planar_slide_sweep
        handlers={'slide_side_morse':slide_side_morse,'planar_slide_sweep':planar_slide_sweep,'slide_view_morse':slide_view_morse,'slide_ribbon':slide_ribbon,'jones':jones,'habiro':habiro,'diagram_geometry':diagram_geometry,
                  'two_bridge_status':two_bridge_status,
                  'peripheral_connectivity':peripheral_connectivity,'peripheral_split':peripheral_split,'enhance_connectivity':enhance_connectivity,
                  'enhance_tangle':enhance_tangle,'simplify_morse_tangle':simplify_morse_tangle,
                  'longitude_insertion_word':longitude_insertion_word,'morse_fusion_moments':morse_fusion_moments,
                  'enhance_peripheral_family':enhance_peripheral_family,
                  'import_diagram_family':import_diagram_family,
                  'grid_geometry':grid_geometry,'production_grid':production_grid,
                  'knot_presentation':knot_presentation,'peripheral':peripheral,
                  'peripheral_operator':peripheral_operator,'guess':guess,'identify_jones_formula':identify_jones_formula,
                  'annihilation':annihilation,'minimality':minimality}
        value=handlers[data['operation']](data['payload'])
        result={'ok':True,'value':value}
    except Exception as exc:
        traceback.print_exc()
        result={'ok':False,'kind':type(exc).__name__,'error':str(exc)}
    response.write_text(json.dumps(result,default=lambda x:int(x) if hasattr(x,'__index__') else str(x)))


if __name__=='__main__':main()
