"""Matched exact-algebra benchmark using the same previously evaluated diagrams.

sage -python twobridge/benchmark_residual_vs_matrix.py --repeats 3

No diagram evaluation or previously computed matrix is used in either timed
method. Inputs are immutable peripheral and independent slide reconstructions.
The direct method uses their triangular annular colored-basis conversion.
"""
import argparse
import hashlib
import platform
import statistics
import sys
import time
import uuid
from pathlib import Path
from sage.all import PolynomialRing, matrix
from sage.env import SAGE_VERSION
from figure_eight_pipeline import RUN as RUN41, cyclic_relation, immutable_export
from twist52_pipeline import RUN as RUN52, mirror_coefficient
from figure_eight_formal_residual import shift
from trefoil_pipeline import ROOT, DEFAULT_DB
from skein_store import Store, digest
from quantum_longitude import FM, tm, M


def load_inputs(knot, store):
    rank, run = (3, RUN41) if knot == '4_1' else (4, RUN52)
    Y = PolynomialRing(FM, 'y'); y = Y.gen()
    dependencies = {}
    def read(name, j):
        ref = store.get(run, 'reconstruction', f'{name}:{j}')
        if ref is None:
            raise ValueError(f'missing {knot} evaluated diagram {name}:{j}')
        record = store.get(ref['task'], 'result', 0)
        dependencies[f'{name}:{j}'] = {'task': ref['task'], 'sha256': digest(record)}
        result = sum((FM(c)*tm**e*(-(M+1/M))**a*y**b
                      for e,a,b,c in record), Y(0))
        return result
    # These framings are checked against geometry by the original pipelines.
    from le_geometry import peripheral
    from k811_longitude_first_jet import product_jet
    p,q = (5,3) if knot == '4_1' else (7,5)
    powers = {}
    for slope, name in enumerate(('U','V')):
        _, first = product_jet(peripheral(p,q,slope)[0], 0)
        framing = first(x=-2,y=-2)/6+slope
        assert framing.denominator() == 1
        for j in range(rank):
            powers[name,j] = read(name,j)*(-tm**3)**(-int(framing))
    maxdegree = max(v.degree() for v in powers.values())
    rows = {}
    for j in range(maxdegree-rank+1):
        row = read('right',j)-read('left',j)
        assert row.degree() == rank+j
        rows[rank+j] = row/row.leading_coefficient()
    # Mirror all coefficients before either algorithm; y is unchanged.
    if knot == '5_2':
        def mirror(poly):
            return Y([mirror_coefficient(c) for c in poly.list()])
        powers = {k: mirror(v) for k,v in powers.items()}
        rows = {k: mirror(v) for k,v in rows.items()}
    S = [Y(1), y]
    for j in range(2, rank):
        S.append(y*S[-1]-S[-2])
    # Convert evaluated y^j insertions to evaluated S_j(y) insertions.
    colored = {(name,j): sum((S[j][i]*powers[name,i] for i in range(j+1)),Y(0))
               for name in ('U','V') for j in range(rank)}
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    op,meta = OpStore().best(knot,'A')
    assert meta['ord'] == rank
    a = [sum((FM(c)*tm**(-4*(e-j))*M**(2*j)
              for (b,j,e),c in op.items() if b == i),FM(0)) for i in range(rank+1)]
    return {'knot':knot, 'rank':rank, 'run':run, 'Y':Y, 'S':S,
            'powers':powers, 'colored':colored, 'rows':rows, 'coefficients':a,
            'operator_revision':meta, 'operator_sha256':digest([[*k,c] for k,c in sorted(op.items())]),
            'dependencies':dependencies}


def reduce_image(data, image):
    while image.degree() >= data['rank']:
        image -= image.leading_coefficient()*data['rows'][image.degree()]
    return image


def direct(data, coefficients=None):
    """Skew Horner on combined unreduced colored expressions; no action columns."""
    rank, Y, S = data['rank'], data['Y'], data['S']
    a = data['coefficients'] if coefficients is None else coefficients
    mu = -M if data['knot'] == '4_1' else -1/M
    slope_factor = tm if data['knot'] == '4_1' else 1/tm
    ratio = -(tm**-2*M-tm**2/M)/(M-1/M)
    w = Y(shift(a[rank],-rank))
    steps = []
    for i in reversed(range(rank)):
        remainder = w
        fused = [FM(0)]*rank
        for j in reversed(range(rank)):
            fused[j] = remainder[j]
            remainder -= fused[j]*S[j]
        assert remainder == 0
        fused = list(map(shift,fused))
        u = sum((c*data['colored']['U',j] for j,c in enumerate(fused)),Y(0))
        v = sum((c*data['colored']['V',j] for j,c in enumerate(fused)),Y(0))
        w = reduce_image(data,(slope_factor*v-u/mu)/(mu-1/mu)/ratio)
        w += shift(a[i],-i)
        steps.append(list(map(str,[w[j] for j in range(rank)])))
    return {'residual':list(map(str,[w[j] for j in range(rank)])),
            'zero':w == 0, 'horner_steps':steps}


def full_matrix(data):
    """Construct all action columns and extract the first cyclic relation."""
    rank = data['rank']; mu = -M if data['knot'] == '4_1' else -1/M
    slope_factor = tm if data['knot'] == '4_1' else 1/tm
    ratio = -(tm**-2*M-tm**2/M)/(M-1/M)
    columns = []
    for j in range(rank):
        image = (slope_factor*data['powers']['V',j]-data['powers']['U',j]/mu)/(mu-1/mu)/ratio
        reduced = reduce_image(data,image)
        columns.append([reduced[i] for i in range(rank)])
    E = matrix(FM,columns).transpose()
    relation,C = cyclic_relation(E)
    a = data['coefficients']
    assert relation == [c/a[-1] for c in a]
    return E, relation


def benchmark(repeats=3, db=DEFAULT_DB):
    store = Store(db)
    attempt = uuid.uuid4().hex
    sources = {name:hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
               for name in ('benchmark_residual_vs_matrix.py','figure_eight_formal_residual.py',
                            'figure_eight_pipeline.py','twist52_pipeline.py','quantum_longitude.py')}
    report = {'schema':'matched-skein-residual-matrix-benchmark-v1', 'attempt':attempt,
              'sage':SAGE_VERSION,'platform':platform.platform(),'sources':sources,
              'conditions':{'coefficient_field':'Q(t,M)', 'diagram_evaluation_timed':False,
                            'sage_startup_timed':False,'previous_matrix_used_by_algorithms':False,
                            'shared_inputs':'exact evaluated unreduced peripheral diagrams and independent slide rows',
                            'direct':'combined colored-basis skew Horner, exact residual',
                            'matrix':'all longitude action columns, first cyclic relation, stored operator comparison',
                            'inverse_identity_checks_timed':False,
                            'colored_kernel_origin':'triangular conversion of existing exact cable evaluations; no new fusion evaluation',
                            'repeats':repeats,'execution':'sequential alternating method order'},'knots':{}}
    task = digest({'schema':report['schema'],'sources':sources,'attempt':attempt})
    for knot in ('4_1','5_2'):
        start = time.perf_counter(); data = load_inputs(knot,store)
        loading = time.perf_counter()-start
        print(knot,'shared input preparation seconds',round(loading,4),flush=True)
        times = {'direct':[], 'matrix':[]}; results = {}
        for trial in range(repeats):
            for method in (('direct','matrix') if trial%2 == 0 else ('matrix','direct')):
                start = time.perf_counter()
                result = direct(data) if method == 'direct' else full_matrix(data)
                elapsed = time.perf_counter()-start
                times[method].append(elapsed); results[method] = result
                store.event(task,'measurement',knot=knot,trial=trial,method=method,seconds=elapsed)
                print(knot,'trial',trial,method,'seconds',round(elapsed,4),flush=True)
        assert results['direct']['zero']
        # Independent previously certified matrix only read after both timed algorithms.
        old = store.get(data['run'],'matrix',0)
        expected = matrix(FM,[[FM(c) for c in row] for row in old['reduced_E']])
        assert expected == results['matrix'][0]
        bad = list(data['coefficients']); bad[0] += 1
        assert direct(data,bad)['residual'] == ['1']+['0']*(data['rank']-1)
        medians = {name:statistics.median(v) for name,v in times.items()}
        record = {'rank':data['rank'],'shared_input_preparation_seconds':loading,
                  'seconds':times,'median_seconds':medians,
                  'matrix_over_direct_median_ratio':medians['matrix']/medians['direct'],
                  'direct_result':results['direct'],'matches_independent_matrix':True,
                  'constant_coefficient_plus_one_residual':['1']+['0']*(data['rank']-1),
                  'operator_revision':data['operator_revision'],'operator_sha256':data['operator_sha256'],
                  'dependencies':data['dependencies']}
        report['knots'][knot] = record
        store.put(task,'knot',knot,record)
    store.put(task,'result',0,report)
    target = immutable_export('skein_residual_matrix_benchmark',report)
    print('Saved',target,flush=True)
    for knot,r in report['knots'].items():
        print(knot,r['median_seconds'],'matrix/direct',r['matrix_over_direct_median_ratio'],flush=True)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repeats',type=int,default=3)
    parser.add_argument('--db',type=Path,default=DEFAULT_DB)
    args = parser.parse_args()
    if args.repeats < 1:parser.error('positive repeats required')
    benchmark(args.repeats,args.db)
