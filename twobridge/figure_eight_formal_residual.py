"""Exact matrix-free 4_1 residual using formal relative fusion and 6j moves.

sage -python twobridge/figure_eight_formal_residual.py

No probe colors, finite-field samples, longitude matrices, orbit data, or
peripheral recurrence are input. Existing independent slide rows are reused.
"""
import hashlib
import sys
import time
from pathlib import Path
from sage.all import PolynomialRing
from relative_fusion import evaluate,encode_poly,decode_poly,R,KL
from figure_eight_fused_residual import diagram_record
from figure_eight_pipeline import RUN as SLIDE_RUN,immutable_export
from trefoil_pipeline import ROOT,DEFAULT_DB
from skein_store import Store,digest
from le_geometry import peripheral,as_curve
from basis_geometry import basis
from bracket_first_jet import product_jet
from quantum_longitude import FM,tm,M


def shift(value,power=1):
    value=FM(value)
    def substitute(poly):
        return sum((FM(a)(M=tm**(-2*power)*M)*tm**i for i,a in enumerate(poly.list())),FM(0))
    return substitute(value.numerator())/substitute(value.denominator())


def run(db=DEFAULT_DB,operator_override=None):
    started=time.time();store=Store(db)
    sources={name:hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
             for name in ('relative_fusion.py','figure_eight_formal_residual.py','graph_bracket.py',
                          'skein2disk.py','le_geometry.py','basis_geometry.py', 'bracket_first_jet.py')}
    sources['recoupling.py']=hashlib.sha256((ROOT/'skein/recoupling.py').read_bytes()).hexdigest()
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    operator,meta=operator_override if operator_override is not None else OpStore().best('4_1','A')
    if operator is None or meta['ord']!=3:raise ValueError('stored order-three 4_1 operator required')
    design={'schema':'4_1-formal-fused-residual-v1','sources':sources,'operator_revision':meta,
            'operator_sha256':digest([[*k,c] for k,c in sorted(operator.items())]),
            'presentation':[5,3],'source_conversion':'q=t^-4, stored x=q^-1 M^2',
            'meridian':'x=xprime=-(M+M^-1)','coefficient_twist':'sigma(M)=t^-2 M',
            'coefficient_field':'Q(t,M)','output_coordinates':['x','xprime','y'],
            'longitude_matrix_input':False,'numerical_probes':False}
    task=digest(design);store.put(task,'input',0,design)
    Y=PolynomialRing(FM,'y'); y=Y.gen();xm=-(M+1/M);mu=-M
    slide_rows={};slide_dependencies={};slide_reconstructions={}
    def decode_slide(record):
        return sum((FM(c)*tm**e*xm**a*y**b for e,a,b,c in record),Y(0))
    for j in range(4):
        values=[]
        for name in ('left','right'):
            reference=store.get(SLIDE_RUN,'reconstruction',f'{name}:{j}')
            if reference is None:raise ValueError('independent 4_1 slide diagrams required')
            record=store.get(reference['task'],'result',0)
            if record is None:raise ValueError('missing slide reconstruction')
            slide_reconstructions[f'{name}:{j}']=record
            values.append(decode_slide(record));slide_dependencies[f'{name}:{j}']=reference['task']
        relation=values[1]-values[0]
        if relation.degree()!=3+j:raise ValueError('slide leading degree mismatch')
        slide_rows[3+j]=relation/relation.leading_coefficient()
    store.put(task,'dependencies','slides',slide_dependencies)
    kernels={};kernel_dependencies={};framings={};kernel_records={}
    for slope,name in enumerate(('U','V')):
        points=peripheral(5,3,slope)[0]
        _,first=product_jet(points,0);w=first(x=-2,y=-2)/6
        if w.denominator()!=1:raise ValueError('nonintegral peripheral framing')
        framings[name]=int(w+slope)
        for color in range(3):
            curves=[as_curve(points)]+(basis(1) if color else [])
            colors=[1]+([color] if color else [])
            spec={'schema':'formal-relative-colored-kernel-v1','geometry':diagram_record(curves),
                  'colors':colors,'sources':{k:v for k,v in sources.items() if k!='figure_eight_formal_residual.py'}}
            key=digest(spec);kernel_dependencies[f'{name}:{color}']=key
            store.put(key,'input',0,spec)
            result=store.get(key,'result',0)
            if result is None:
                value,stats=evaluate(curves,colors,store=store,task=key)
                result={'polynomial':encode_poly(value),'stats':stats}
                store.put(key,'result',0,result)
            formal=decode_poly(result['polynomial'])
            kernel_records[f'{name}:{color}']=result
            transported=Y(0)
            for (a,b,d),coefficient in formal.dict().items():
                # First retain the actual relative output, then identify x'=x.
                c=FM(coefficient.numerator()(tm))/FM(coefficient.denominator()(tm))
                transported+=c*xm**(a+b)*y**d
            kernels[name,color]=transported*(-tm**3)**(-framings[name])
            print('formal kernel',name,color,'degree',transported.degree(),
                  'terms',len(formal.dict()),'seconds',round(time.time()-started,2),flush=True)
    store.put(task,'dependencies','kernels',kernel_dependencies)
    coefficients=[sum((FM(c)*tm**(-4*(e-j))*M**(2*j)
                       for (b,j,e),c in operator.items() if b==i),FM(0)) for i in range(4)]
    ratio=-(tm**-2*M-tm**2/M)/(M-1/M)

    horner_steps=[]
    def apply_one(w,slot):
        fused=[shift(w[0]+w[2]),shift(w[1]),shift(w[2])]
        u=sum((c*kernels['U',j] for j,c in enumerate(fused)),Y(0))
        v=sum((c*kernels['V',j] for j,c in enumerate(fused)),Y(0))
        image=(tm*v-u/mu)/(mu-1/mu)/ratio
        work=image;reductions=[]
        while work.degree()>=3:
            d=work.degree();c=work.leading_coefficient()
            if d not in slide_rows:raise ValueError('missing separately evaluated slide degree')
            reductions.append([int(d),str(c)])
            work-=c*slide_rows[d]
        output=[work[i] for i in range(3)]
        record={'input':list(map(str,w)),
                  'shifted_fused_input':list(map(str,fused)),
                  'unreduced':list(map(str,image.list())),'slide_reductions':reductions,
                  'output':list(map(str,output))}
        store.put(task,'horner_step',slot,record);horner_steps.append(record)
        print('exact fused Horner step',slot,'zero coordinates',[not c for c in output],
              'seconds',round(time.time()-started,2),flush=True)
        return output

    # u_j = T u_(j+1) + sigma^(-j)(a_j) empty; u_0 = Ahat empty.
    w=[shift(coefficients[3],-3),FM(0),FM(0)]
    for i in (2,1,0):
        w=apply_one(w,2-i);w[0]+=shift(coefficients[i],-i)
    result={'design':design,'residual':list(map(str,w)),'zero':not any(w),
            'kernel_dependencies':kernel_dependencies,'slide_dependencies':slide_dependencies,
            'relative_kernels':kernel_records,'slide_reconstructions':slide_reconstructions,
            'stored_operator_coefficients':[[*k,c] for k,c in sorted(operator.items())],
            'horner_steps':horner_steps,
            'surface_framing_exponents':framings,'longitude_matrix_constructed':False,
            'generic_identity_over_Q_t_M':not any(w),
            'jones_minimality_claimed':False,'lean_certified':False,
            'method':'6j fusion-channel kernels, shared relative TL frontier, exact skew Horner and slide reduction'}
    store.put(task,'result',0,result)
    target=immutable_export('figure_eight_formal_fused_residual',result)
    store.event(task,'completed',seconds=time.time()-started,zero=result['zero'])
    print('EXACT residual',result['residual'],'saved',target,flush=True)
    return result


if __name__=='__main__':run()
