"""Geometric input adapters for the knot-independent residual engine.

Built-in small-knot adapters replay the existing independent geometric
reconstructions. Other two-bridge presentations can generate the same
U-only data with relative JW/6j fusion. A general knot can supply a trace
manifest through the CLI; its geometric identification is an explicit input.
"""
import hashlib
import json
import sqlite3
from pathlib import Path
from sage.all import QQ, PolynomialRing, matrix, Knot, BraidGroup, binomial
from skein_store import digest, Store
from trefoil_pipeline import ROOT, DEFAULT_DB
from annihilation_trace import ForwardTrace

SMALL = {'3_1':([3,1],[1,1,1]), '4_1':([5,3],[1,-2,1,-2]),
         '5_1':([5,1],[1]*5), '5_2':([7,5],[1,1,1,2,-1,2])}


def stored_operator(knot,kind,path=None,revision=None):
    path=Path(path or ROOT/'out/jonesrec_ops.sqlite').expanduser().resolve()
    with sqlite3.connect(path.as_uri()+'?mode=ro',uri=True) as db:
        if revision is None:
            row=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=? '
                           'ORDER BY valid DESC,ord,terms,id DESC LIMIT 1',(knot,kind)).fetchone()
        else:
            row=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=? AND id=?',
                           (knot,kind,int(revision))).fetchone()
    if row is None:raise ValueError('missing stored %s operator for %s'%(kind,knot))
    result={'revision':row[0],'order':row[1],'coefficients':json.loads(row[2])}
    validate_operator(result)
    return result


def validate_operator(record):
    """Never certify a silently truncated or malformed stored operator."""
    order=record.get('order');rows=record.get('coefficients')
    if type(order) is not int or order<0 or not isinstance(rows,list) or not rows:
        raise ValueError('invalid operator order/coefficients')
    collected={}
    for row in rows:
        if not isinstance(row,(list,tuple)) or len(row)!=4 or any(type(v) is not int for v in row):
            raise ValueError('operator rows must be four integers')
        b,j,e,c=row
        if not 0<=b<=order:raise ValueError('operator shift outside declared order')
        key=(b,j,e);collected[key]=collected.get(key,0)+c
    if not any(c and b==order for (b,j,e),c in collected.items()):
        raise ValueError('operator actual order differs from declared order')
    return record


def convert_trace(raw,mirror):
    from quantum_longitude import K as TX
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();Z=PolynomialRing(T,'z');z=Z.gen()
    def convert(c):
        c=TX(c)
        def sub(p):
            if any(j%2 for i,j in p.dict()):raise ValueError('trace does not descend to z=x^2-2')
            return sum(T(a)*t**(-i if mirror else i)*(z+2)**(j//2)
                       for (i,j),a in p.dict().items())
        return Z(sub(c.numerator())/sub(c.denominator()))
    return [[str(convert(c)) for c in row] for row in raw]


def fused_trace(p,b,store,max_states=None):
    """Generate U only; all kernels and full frontiers are immutable/resumable."""
    from relative_fusion import evaluate,encode_poly,decode_poly
    from figure_eight_fused_residual import diagram_record
    from le_geometry import peripheral,as_curve
    from slide_geometry import slide
    from basis_geometry import basis
    from bracket_first_jet import product_jet
    from quantum_longitude import K,t,x,Y,y,SlideReducer
    if p<3 or p%2!=1:raise ValueError('odd two-bridge numerator >=3 required')
    rank=(p+1)//2
    curves={'U':peripheral(p,b,0)[0]}
    curves.update(dict(zip(('left','right'),slide(p,b))))
    sources={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
             for name in ('relative_fusion.py','fusion_tangle.py','le_geometry.py','slide_geometry.py')}
    sources['recoupling.py']=hashlib.sha256((ROOT/'skein/recoupling.py').read_bytes()).hexdigest()
    dependencies={};colored={};ordinary={}
    def kernel(name,j):
        if (name,j) in colored:return colored[name,j]
        links=[as_curve(curves[name])]+(basis(1) if j else [])
        colors=[1]+([j] if j else [])
        spec={'schema':'generic-U-only-colored-kernel-v1','geometry':diagram_record(links),
              'colors':colors,'sources':sources}
        key=digest(spec);store.put(key,'input',0,spec);result=store.get(key,'result',0)
        if result is None:
            print('FUSION',name,j,key,flush=True)
            value,stats=evaluate(links,colors,store=store,task=key,max_states=max_states,progress=True)
            result={'polynomial':encode_poly(value),'stats':stats};store.put(key,'result',0,result)
        out=Y(0)
        for (a,b,d),c in decode_poly(result['polynomial']).dict().items():
            co=K(c.numerator()(t))/K(c.denominator()(t));out+=co*x**(a+b)*y**d
        dependencies[f'{name}:{j}']={'task':key,'sha256':digest(result)}
        colored[name,j]=out;return out
    def ordinary_kernel(name,j):
        if (name,j) not in ordinary:
            out=kernel(name,j)
            for k in range(1,j//2+1):out-=(-1)**k*binomial(j-k,k)*ordinary_kernel(name,j-2*k)
            ordinary[name,j]=out
        return ordinary[name,j]
    columns=[ordinary_kernel('U',j) for j in range(rank)]
    maximum=max(c.degree() for c in columns)
    rows={rank+j:ordinary_kernel('right',j)-ordinary_kernel('left',j)
          for j in range(maximum-rank+1)}
    U=SlideReducer(rank,rows).columns(columns)
    framing=product_jet(curves['U'],0)[1](x=-2,y=-2)/6
    if framing.denominator()!=1:raise ValueError('nonintegral framing')
    U*=(-K(t)**3)**(-int(framing))
    return [[str(c) for c in row] for row in U.rows()],dependencies


def load(knot,presentation=None,braid=None,manifest=None,max_states=None):
    store=Store(DEFAULT_DB)
    if manifest:
        data=json.loads(Path(manifest).read_text())
        if data.get('knot')!=knot:raise ValueError('trace manifest knot mismatch')
        if data.get('q')!='t^-4':raise ValueError('trace convention must be q=t^-4')
        ForwardTrace(data['U_polynomial_in_z'],data['initial'])
        # Supplied geometry is an input assumption, never a producer proof flag.
        data['geometric_provenance_scope']='supplied trace identification; algebraic certificate relative to this input'
        return data
    if knot in SMALL:
        default_presentation,default_braid=SMALL[knot]
        if presentation is not None and list(presentation)!=default_presentation:
            raise ValueError('built-in presentation override conflicts with cached geometry')
        if braid is not None and list(braid)!=default_braid:
            raise ValueError('built-in braid override conflicts with cached geometry')
        presentation=list(default_presentation);braid=list(default_braid)
    if presentation is None or braid is None:
        raise ValueError('supply --trace, or --presentation p b and --braid for geometric generation')
    p,b=map(int,presentation)
    if knot=='5_1':
        from cinquefoil_c_trace_solution import run
        prepared=run(prepare_only=True)
        U=prepared['U_polynomial_in_z'];dependencies=prepared['dependencies'];mirror=prepared['mirror']
    else:
        if knot=='4_1':
            from figure_eight_c_trace_solution import load_trace
            raw,dependencies=load_trace(store)
        elif knot=='5_2':
            from twist52_c_trace_solution import load_trace
            raw,dependencies=load_trace(store)
        elif knot=='3_1':
            from trefoil_pipeline import check, RUN
            check(DEFAULT_DB)
            raw=store.get(RUN,'matrix',0)['U']
            dependencies={'trefoil_matrix':{'task':RUN,'kind':'matrix','slot':0,
                                          'sha256':digest(store.get(RUN,'matrix',0))}}
        else:raw,dependencies=fused_trace(p,b,store,max_states)
        T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();delta=-t**2-t**-2
        initial=list(map(str,[delta**i for i in range(len(raw))]))
        # Ordinary Jones fixes handedness independently of stored H and A.
        word=list(map(int,braid));strands=max(map(abs,word))+1
        ordinary=Knot(BraidGroup(strands)(word)).colored_jones_polynomial(2)
        expected=sum(T(c)*t**(-4*int(e)) for e,c in ordinary.dict().items())
        match=[]
        for mirror in (False,True):
            candidate=convert_trace(raw,mirror);system=ForwardTrace(candidate,initial)
            C=system.prefix(2);q=t**-4
            J2=C[0][0]+(q**2+q**-2-q-q**-1)*C[1][0]
            if J2==expected:match.append((mirror,candidate))
        if not match:raise ValueError('geometric trace handedness fails independent ordinary Jones')
        mirror,U=match[0]
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();delta=-t**2-t**-2
    return {'schema':'geometric-inverse-Habiro-trace-input-v1','knot':knot,
            'presentation':[p,b],'independent_braid':list(braid),'mirror':mirror,
            'U_polynomial_in_z':U,'initial':list(map(str,[delta**i for i in range(len(U))])),
            'q':'t^-4','dependencies':dependencies,
            'geometric_provenance_scope':'algebraic certificate relative to cached geometric kernel outputs; slide reduction and handedness replayed, diagram evaluation not independently certified'}
