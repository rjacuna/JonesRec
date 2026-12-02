"""Matrix-free 4_1 stored-operator experiment using genuinely colored cores.

sage -python twobridge/figure_eight_fused_residual.py

This is a finite-field experiment, NOT an all-q annihilation certificate.
Only the independent handle-slide diagram reconstructions are reused. No
longitude matrix, orbit, or fitted peripheral recurrence is loaded.
"""
import argparse
import hashlib
import sys
import time
from pathlib import Path
from sage.all import GF, PolynomialRing
from colored_relative import KLField, compile_tangle, evaluate, relative_degree_bound
from skein_store import Store,digest
from figure_eight_pipeline import RUN as SLIDE_RUN, immutable_export
from trefoil_pipeline import ROOT, DEFAULT_DB
from le_geometry import peripheral,as_curve
from basis_geometry import basis
from bracket_first_jet import product_jet


def diagram_record(curves):
    return [{'vertices':[[str(a),str(b)] for a,b in c.v],
             'height':[[str(z[0]),str(z[1])] if isinstance(z,tuple) else str(z)
                       for z in c.layers]}
            for c in curves]


def run(db=DEFAULT_DB,prime=1000003,tvalue=2,probe=6):
    start=time.time(); store=Store(db); field=GF(prime); aa=field(tvalue)
    rules=KLField(field,aa)
    if probe < 6:
        raise ValueError('need seven distinct admissible output-channel samples')
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    operator,meta=OpStore().best('4_1','A')
    if operator is None or meta['ord'] != 3:
        raise ValueError('expected stored order-three 4_1 operator')
    design={'schema':'4_1-fused-residual-experiment-v1','prime':int(prime),
            't':int(tvalue),'base_probe':int(probe),'operator_revision':meta,
            'operator_sha256':digest([[*k,c] for k,c in sorted(operator.items())]),
            'matrix_input':False,'all_q_annihilation_proved':False,
            'sources':{p:hashlib.sha256((Path(__file__).parent/p).read_bytes()).hexdigest()
                       for p in ('colored_relative.py','figure_eight_fused_residual.py')}}
    task=digest(design); store.put(task,'input',0,design)
    poly=PolynomialRing(field,'y'); yy=poly.gen()
    # Read only independent diagram reconstructions; deliberately do not read
    # any matrix/comparison binding or exported longitude matrix.
    slide_records={}; slide_dependencies={}
    for name in ('left','right'):
        for j in range(4):
            reference=store.get(SLIDE_RUN,'reconstruction',f'{name}:{j}')
            if reference is None:
                raise ValueError('independent 4_1 slide reconstructions required')
            record=store.get(reference['task'],'result',0)
            if record is None:
                raise ValueError('missing slide diagram reconstruction')
            slide_records[name,j]=record
            slide_dependencies[f'{name}:{j}']=reference['task']
    store.put(task,'dependencies','slides',slide_dependencies)
    diagrams={}; framing={}; evaluation_dependencies=set(); degree_bounds={}
    for slope,name in enumerate(('U','V')):
        points=peripheral(5,3,slope)[0]
        _,first=product_jet(points,0)
        writhe=first(x=-2,y=-2)/6
        if writhe.denominator()!=1:
            raise ValueError('nonintegral framing calibration')
        framing[name]=int(writhe+slope)
        for color in range(3):
            degree_bounds[f'{name}:{color}']=int(relative_degree_bound(
                [as_curve(points)]+basis(color)))
            curves=[as_curve(points)]+(basis(1) if color else [])
            colors=[1]+([color] if color else [])
            diagrams[name,color]=(compile_tangle(curves),colors,diagram_record(curves))
    degree_bound=max(degree_bounds.values())
    if degree_bound!=6:
        raise ValueError('unexpected topological output degree bound')
    store.put(task,'degree_bounds',0,degree_bounds)

    def colored_value(name,color,a,total):
        compiled,colors,geometry=diagrams[name,color]
        spec={'schema':'relative-kl-probe-v1','geometry':geometry,'colors':colors,
              'probe_colors':[a,a],'total':total,'prime':int(prime),'t':int(tvalue),
              'engine_sha256':design['sources']['colored_relative.py']}
        key=digest(spec); evaluation_dependencies.add(key)
        old=store.get(key,'result',0)
        if old is None:
            store.put(key,'input',0,spec)
            value,stats=evaluate(compiled,colors,(a,a),total,rules)
            old={'value':int(value),'stats':stats}
            store.put(key,'result',0,old)
        return field(old['value'])*(-aa**3)**(-framing[name])

    def rows(a):
        xm=-(aa**(2*a+2)+aa**(-2*a-2))
        def decode(record):
            return sum((field(c)*aa**e*xm**j*yy**k for e,j,k,c in record),poly(0))
        answer={}
        for j in range(4):
            relation=decode(slide_records['right',j])-decode(slide_records['left',j])
            if relation.degree()!=3+j:
                raise ValueError('slide leading coefficient vanished')
            answer[3+j]=relation/relation.leading_coefficient()
        return answer

    def apply_one(w,a,slot):
        # w0+w1*y+w2*y^2 = (w0+w2)*S0+w1*S1+w2*S2.
        fused=[w[0]+w[2],w[1],w[2]]
        meridian=aa**(-2*(a+1)); mu=-meridian
        ratio=-(aa**-2*meridian-aa**2/meridian)/(meridian-1/meridian)
        samples=[]
        for total in range(0,2*(degree_bound+1),2):
            point=-(aa**(2*total+2)+aa**(-2*total-2))
            uu=field(0); vv=field(0)
            for color,coefficient in enumerate(fused):
                if coefficient:
                    uu+=coefficient*colored_value('U',color,a,total)
                    vv+=coefficient*colored_value('V',color,a,total)
            value=(aa*vv-uu/mu)/(mu-1/mu)/ratio
            samples.append((point,value))
        if len({point for point,value in samples})!=degree_bound+1:
            raise ValueError('output-channel interpolation points collide')
        image=poly.lagrange_polynomial(samples)
        # The independent exact degree bound makes this interpolation unique.
        slide_rows=rows(a); work=image; reductions=[]
        while work.degree()>=3:
            degree=work.degree(); coefficient=work.leading_coefficient()
            reductions.append([int(degree),int(coefficient)])
            work-=coefficient*slide_rows[degree]
        result=[work[i] for i in range(3)]
        record={'probe':a,'input_power_basis':list(map(int,w)),
                'input_fused_basis':list(map(int,fused)),
                'channel_samples':[[int(x),int(v)] for x,v in samples],
                'unreduced_polynomial':list(map(int,image.list())),
                'slide_reductions':reductions,'output':list(map(int,result))}
        store.put(task,'horner_step',slot,record)
        print('fused Horner step',slot,'probe',a,'output',list(map(int,result)),
              'seconds',round(time.time()-start,2),flush=True)
        return result

    meridian=aa**(-2*(probe+1))
    coefficients=[sum((field(c)*aa**(-4*(e-j))*meridian**(2*j)
                       for (b,j,e),c in operator.items() if b==i),field(0)) for i in range(4)]
    w=[coefficients[3],field(0),field(0)]
    for i in (2,1,0):
        # Numeric skew-Horner follows the diagonal M, sigma(M), sigma^2(M).
        # Coefficients ai are all evaluated at the BASE meridian and held fixed.
        w=apply_one(w,probe+i,2-i)
        w[0]+=coefficients[i]
    record={'design':design,'residual':list(map(int,w)),
            'zero':not any(w),'evaluation_dependencies':sorted(evaluation_dependencies),
            'slide_dependencies':slide_dependencies,'longitude_matrix_constructed':False,
            'degree_bounds':degree_bounds,
            'colored_core_maximum':2,'output_degree_bound_used':6,
            'bound_provenance':'independent cancellation-free max-plus contraction of diagram connectivity',
            'claim':'finite-field matrix-free experiment only; not an all-q proof'}
    store.put(task,'result',0,record)
    target=immutable_export('figure_eight_fused_residual',record)
    store.event(task,'completed',seconds=time.time()-start)
    print('residual',record['residual'],'saved',target,flush=True)
    return record


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--db',type=Path,default=DEFAULT_DB)
    parser.add_argument('--prime',type=int,default=1000003)
    parser.add_argument('--t',type=int,default=2)
    parser.add_argument('--probe',type=int,default=6)
    args=parser.parse_args()
    run(args.db,args.prime,args.t,args.probe)
