"""Certify stored H_5_1 from independently fused geometric trace inputs.

All parameters remain symbolic over QQ(t,s). No stored Jones recurrence,
second peripheral slope, numerical color probes, or oriented matrix is read.
"""
import hashlib
import json
import sqlite3
from pathlib import Path
from sage.all import QQ, PolynomialRing, matrix, binomial, Knot, BraidGroup
from relative_fusion import evaluate, encode_poly, decode_poly
from figure_eight_fused_residual import diagram_record
from figure_eight_pipeline import immutable_export
from le_geometry import peripheral, as_curve, knot
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from quantum_longitude import K as TX, t as tx, x as xx, Y, y, SlideReducer
from graph_bracket import bracket
from k811_quantum_slide import ambient
from skein_store import Store, digest
from trefoil_pipeline import DEFAULT_DB, ROOT
from newton_trace_intertwiner import NewtonTraceSystem, check_uniform_Newton_identity


def run(max_degree=6,prepare_only=False):
    store = Store(DEFAULT_DB)
    names = ('cinquefoil_c_trace_solution.py', 'relative_fusion.py', 'fusion_tangle.py',
             'newton_trace_intertwiner.py', 'le_geometry.py', 'slide_geometry.py',
             'graph_bracket.py', 'skein2disk.py', 'quantum_longitude.py')
    sources = {name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
               for name in names}
    sources['recoupling.py'] = hashlib.sha256((ROOT/'skein/recoupling.py').read_bytes()).hexdigest()
    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro', uri=True) as db:
        rev, order, rows = db.execute("SELECT id,ord,coeffs FROM ops WHERE knot='5_1' AND kind='C' "
                                     'ORDER BY valid DESC,ord,terms,id DESC LIMIT 1').fetchone()
    stored = {'revision': rev, 'order': order, 'coefficients': json.loads(rows)}
    design = {'schema': 'cinquefoil-symbolic-H-trace-v1', 'presentation': [5, 1],
              'stored_H': stored, 'sources': sources, 'coefficient_field': 'QQ(t,s)'}
    task = digest(design); store.put(task, 'input', 0, design)
    old = store.get(task, 'result', 0)
    if old is not None:
        print('REUSED', task, flush=True); return old
    print('TASK', task, flush=True)
    curves = {'U': peripheral(5,1,0)[0]}
    curves.update(dict(zip(('left','right'), slide(5,1))))
    dependencies = {}; colored = {}; ordinary = {}
    def kernel(name, j):
        if (name,j) in colored: return colored[name,j]
        links = [as_curve(curves[name])] + (basis(1) if j else [])
        colors = [1] + ([j] if j else [])
        spec = {'schema':'cinquefoil-formal-colored-kernel-v1', 'geometry':diagram_record(links),
                'colors':colors, 'sources':{k:v for k,v in sources.items()
                    if k in ('relative_fusion.py','fusion_tangle.py','recoupling.py','graph_bracket.py','skein2disk.py')}}
        key = digest(spec); store.put(key, 'input', 0, spec)
        result = store.get(key, 'result', 0)
        if result is None:
            print('KERNEL', name, j, key, flush=True)
            value, stats = evaluate(links, colors, store=store, task=key,
                                    max_states=None, progress=True)
            result = {'polynomial':encode_poly(value), 'stats':stats}
            store.put(key, 'result', 0, result)
        formal = decode_poly(result['polynomial']); out = Y(0)
        for (a,b,d), c in formal.dict().items():
            co = TX(c.numerator()(tx))/TX(c.denominator()(tx))
            out += co*xx**(a+b)*y**d
        colored[name,j] = out
        dependencies[f'{name}:{j}'] = {'task':key, 'sha256':digest(result)}
        return out
    def ordinary_kernel(name,j):
        if (name,j) not in ordinary:
            out = kernel(name,j)
            for k in range(1,j//2+1):
                out -= (-1)**k*binomial(j-k,k)*ordinary_kernel(name,j-2*k)
            ordinary[name,j] = out
        return ordinary[name,j]
    insertions = [ordinary_kernel('U',j) for j in range(3)]
    maximum = max(p.degree() for p in insertions)
    slides = {3+j:ordinary_kernel('right',j)-ordinary_kernel('left',j)
              for j in range(maximum-3+1)}
    U = SlideReducer(3, slides).columns(insertions)
    framing = product_jet(curves['U'],0)[1](x=-2,y=-2)/6
    assert framing in QQ and framing.denominator()==1
    U *= (-TX(tx)**3)**(-int(framing))
    # Fix handedness using the ordinary Jones polynomial, independently of H.
    points = knot(5,1)[0]
    writhe = product_jet(points,0)[1](x=-2,y=-2)/6
    geometric = sum(TX(c)*tx**e for e,c in ambient(bracket([as_curve(points)])).items())
    geometric *= (-TX(tx)**3)**(-int(writhe))/(-TX(tx)**2-TX(tx)**-2)
    expected_poly = Knot(BraidGroup(2)([1]*5)).colored_jones_polynomial(2)
    expected = sum(TX(c)*tx**(-4*int(e)) for e,c in expected_poly.dict().items())
    if geometric == expected: mirror = False
    elif geometric(t=1/tx) == expected: mirror = True
    else: raise ValueError('geometric handedness does not match independent torus Jones')
    T = PolynomialRing(QQ,'t').fraction_field(); t=T.gen();q=t**-4
    PS=PolynomialRing(T,'s');K=PS.fraction_field();s=K.gen()
    Z=PolynomialRing(T,'z');z=Z.gen()
    def transport(c):
        c=TX(c)
        def sub(p):
            assert all(j%2==0 for i,j in p.dict())
            return sum(T(a)*t**(-i if mirror else i)*(z+2)**(j//2)
                       for (i,j),a in p.dict().items())
        return Z(sub(c.numerator())/sub(c.denominator()))
    Uz=U.apply_map(transport); degree=int(max(c.degree() for c in Uz.list()))
    H=[sum(K(c)*q**e*s**j for b,j,e,c in stored['coefficients'] if b==i)
       for i in range(order+1)]
    Uj=[matrix(K,3,3,lambda i,j:Uz[j,i][h]) for h in range(degree+1)]
    system=NewtonTraceSystem(Uj,H,q,t**-2,s)
    delta=-t**2-t**-2
    # Ambient brackets are computed independently, rather than assuming seeds.
    initial=[sum(T(c)*t**e for e,c in ambient(bracket(basis(j))).items()) for j in range(3)]
    assert initial==[delta**j for j in range(3)]
    independent_J2=T(sum(T(c)*q**int(e) for e,c in expected_poly.dict().items()))
    seed=[T(1),T((independent_J2-1)/(q**2+q**-2-q-q**-1))]
    prepared={'task':task,'design':design,'dependencies':dependencies,
              'U_polynomial_in_z':[[str(c) for c in row] for row in Uz.rows()],
              'geometric_U':[[str(c) for c in row] for row in U.rows()],
              'framing':int(framing),'mirror':mirror,'operator_coefficients':list(map(str,H)),
              'initial':list(map(str,initial)),'independent_scalar_seed':list(map(str,seed)),
              'geometric_J2':str(geometric),'independent_torus_J2':str(expected),
              'annihilation_proved':False}
    store.put(task,'prepared',0,prepared)
    print('PREPARED',immutable_export('cinquefoil_trace_inputs',prepared),flush=True)
    if prepare_only:return prepared
    found=system.find_certified(initial,seed,max_degree=max_degree)
    if found is None: raise RuntimeError('bounded embedding search exhausted; no nonexistence claim')
    embedding=found['embedding'];certificate=found['checks']
    check_uniform_Newton_identity()
    bad=matrix(K,embedding);bad[1,0]+=1
    assert system.residual(bad)!=0
    result={'task':task,'design':design,'dependencies':dependencies,
            'geometric_U':[[str(c) for c in row] for row in U.rows()],
            'U_polynomial_in_z':[[str(c) for c in row] for row in Uz.rows()],
            'framing':int(framing),'mirror':mirror,
            'geometric_J2':str(geometric),'independent_torus_J2':str(expected),
            'operator_coefficients':list(map(str,H)),
            'embedding':[[str(c) for c in row] for row in embedding.rows()],
            'independent_scalar_seed':list(map(str,seed)),
            'certificate':certificate,'stored_H_annihilates_actual_C':True,
            'symbolic_t':True,'finite_parameter_probes_used':False,
            'corrupt_embedding_rejected':True,'minimality_claimed':False,'lean_certified':False,
            'scope':'U-only inverse-Habiro trace-system certificate with ambient initial data; not literal H in the ordinary boundary quantum torus'}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('cinquefoil_C_trace_solution',result),flush=True)
    return result


if __name__=='__main__':run()
