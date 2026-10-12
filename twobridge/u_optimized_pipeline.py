"""Versioned U input algorithms, independent of stored H and A.

The moments adapter reconstructs unreduced coordinates from certified cuts,
then computes independent slides and uses the existing exact SlideReducer.
The Laurent adapter is useful for low core powers; it does not claim global
fusion compression. Every returned polynomial is symbolic in the parameter.
"""
from sage.all import binomial
from parallel_backend import ordered_map
from le_geometry import peripheral, as_curve
from slide_geometry import slide
from k811_longitude_first_jet import basis
from skein_store import digest
from u_laurent_engine import compile_diagram, evaluate, to_legacy
from u_laurent_crt import reconstruct as crt
from u_moment_engine import compile_curve, evaluate as moments, colors
from u_support import support_witness, bounds, nodes, interpolate, writhe

from certification_progress import report, stage

VERSION = 'u-inputs-v2.0.0'


def curve_for(p, b, name):
    if name == 'U':
        return peripheral(p, b, 0)[0]
    if name not in ('left', 'right'):
        raise ValueError('unknown diagram')
    return slide(p, b)[('left', 'right').index(name)]


def laurent_columns(points, maximum, store=None, max_states=100000,
                    r3=0, beam=1000, modular=False, progress=False):
    """Ordinary powers first; exact triangular conversion to annular colors."""
    powers = []; dependencies = []
    def column(j):
        report('column_started', core_power=j, maximum_core_power=maximum)
        curves = [as_curve(points)]+basis(j)
        spec, compilation = compile_diagram(curves, store, r3=r3, beam=beam)
        task = digest({'schema': VERSION+'-Laurent', 'compilation': compilation,
                       'modular': modular})
        if store:
            store.put(task, 'input', 0, {'compilation': compilation, 'modular': modular})
        if modular:
            value, receipt = crt(spec, store, compilation, max_states, progress)
        else:
            old = store.get(task, 'result', 0) if store else None
            if old is not None:
                from u_laurent_engine import decode
                value = decode(old['polynomial'])
            else:
                value, stats = evaluate(spec, store, task, max_states=max_states, progress=progress)
        report('column_completed', task=task, core_power=j, maximum_core_power=maximum)
        return str(to_legacy(value)), task
    from relative_fusion import P
    records = ordered_map('columns',column,range(maximum+1),key={'points':str(points),'maximum':maximum})
    powers = [P(value) for value,task in records]
    dependencies = [task for value,task in records]
    colored = []
    for j in range(maximum+1):
        colored.append(sum((-1)**k*binomial(j-k, k)*powers[j-2*k] for k in range(j//2+1)))
    return colored, dependencies


def moment_columns(points, maximum, store=None, max_states=100000,
                   method='bilinear', progress=False):
    curve = as_curve(points); witness = support_witness(curve, search=True)
    bound = bounds(witness, maximum); diagram, compilation = compile_curve(points, store)
    design = {'schema': VERSION+'-moment-reconstruction', 'compilation': compilation,
              'maximum_color': maximum, 'support_witness': witness,
              'bound': bound, 'method': method}
    task = digest(design)
    if store:
        store.put(task, 'input', 0, design)
        old = store.get(task, 'result', 0)
        if old is not None:
            from sage.all import PolynomialRing
            from fusion_tangle import KL
            P = PolynomialRing(KL.R, names=('X', 'y'))
            return [P(v) for v in old['polynomials']], old['dependencies'], bound
    values = [dict() for _ in range(maximum+1)]; dependencies = []
    def node(work):
        index,(a,b) = work
        child = digest({'compilation': compilation, 'punctures': [a, a, 2*b], 'method': method})
        if progress: print('MOMENT NODE',index+1,'/',len(nodes(bound)),a,b,child,flush=True)
        value,stats = moments(diagram,a,b,store,child,max_states,method,progress)
        return child,[str(v) for v in colors(value,maximum)]
    from fusion_tangle import KL
    records = ordered_map('moments',node,enumerate(nodes(bound)),key=task)
    for (a,b),(child,scalars) in zip(nodes(bound),records):
        dependencies.append(child)
        for j,scalar in enumerate(scalars): values[j][a,b] = KL.R(scalar)
    encoded = ordered_map('interpolation',lambda v:str(interpolate(v,bound)),values,key=task)
    from sage.all import PolynomialRing
    polynomials = list(map(PolynomialRing(KL.R,names=('X','y')),encoded))
    if store:
        store.put(task, 'result', 0, {'polynomials': list(map(str, polynomials)),
                  'dependencies': dependencies, 'bound': bound,
                  'proved_support_interpolation': True})
    return polynomials, dependencies, bound


def fused_trace(p, b, store, max_states=100000, backend='moments', method='bilinear',
                r3=200, beam=50):
    from quantum_longitude import K, t, x, Y, y, SlideReducer
    from fusion_tangle import KL
    from u_laurent_engine import F
    rank = (p+1)//2; dependencies = {}
    def columns(name, maximum):
        points = curve_for(p, b, name)
        if backend == 'moments':
            polynomials, tasks, bound = moment_columns(points, maximum, store, max_states, method, True)
            def convert(value):
                answer = Y(0)
                for (i, j), c in value.dict().items():
                    c = KL.R(c)
                    answer += K(c.numerator()(t))/K(c.denominator()(t))*x**(2*i)*y**j
                return answer
        else:
            polynomials, tasks = laurent_columns(points, maximum, store, max_states,
                                                 r3=r3, beam=beam,
                                                 modular=backend == 'laurent-crt', progress=True)
            def convert(value):
                answer = Y(0)
                for (a, bb, j), c in F.P(value).dict().items():
                    answer += K(c.numerator()(t))/K(c.denominator()(t))*x**(a+bb)*y**j
                return answer
        dependencies[name] = tasks
        colored = list(map(convert, polynomials)); powers = []
        for j, value in enumerate(colored):
            powers.append(value-sum((-1)**k*binomial(j-k, k)*powers[j-2*k]
                                    for k in range(1, j//2+1)))
        return powers
    with stage('U_columns', rank=int(rank)):
        U = columns('U', rank-1)
    maximum = max(c.degree() for c in U)
    count = max(0, int(maximum)-rank+1)
    rows = {}
    if count:
        def slide_columns(name):
            with stage(name+'_slide_columns',count=int(count)):
                return list(map(str,columns(name,count-1))),dependencies[name]
        outputs = ordered_map('slides',slide_columns,['left','right'],key={'p':p,'b':b,'count':int(count)})
        left,right = [list(map(Y,polys)) for polys,tasks in outputs]
        for name,(_,tasks) in zip(('left','right'),outputs): dependencies[name] = tasks
        rows = {rank+j: right[j]-left[j] for j in range(count)}
    with stage('slide_reduction'):
        matrix = SlideReducer(rank, rows).columns(U)
    matrix *= (-K(t)**3)**(-writhe(as_curve(curve_for(p, b, 'U'))))
    return [[str(c) for c in row] for row in matrix.rows()], dependencies
