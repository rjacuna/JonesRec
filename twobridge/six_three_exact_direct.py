"""Generic exact action of the fixed H-unboiled P12 on the empty 6_3 skein.

Evaluate only colored peripheral kernels requested by skew Horner. Reuse
independent exact slide rows; compute missing colored slide kernels lazily.
No Jones values or recurrence-generated sequence enters geometric reduction.
"""
import hashlib,json,time
from pathlib import Path
from sage.all import PolynomialRing,binomial
from relative_fusion import evaluate,encode_poly,decode_poly
from figure_eight_formal_residual import shift
from figure_eight_fused_residual import diagram_record
from six_three_unboil import K as QX
from six_three_trace_inputs import RUN
from six_three_fused_slide import annulus_certificate
from k811_longitude_first_jet import basis,product_jet
from le_geometry import peripheral,as_curve
from slide_geometry import slide
from quantum_longitude import FM,tm,M,TM,KM,Mpoly
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def transport(text):
    """Substitute whole polynomial dictionaries; normalize only once."""
    f=QX(text)
    def sub(poly):
        if not poly:return FM(0)
        maximum=max(i for i,j in poly.dict());by_t={}
        for (i,j),c in poly.dict().items():by_t.setdefault(4*(maximum-i),{})[2*j]=c
        return FM(TM({i:KM(Mpoly(row)) for i,row in by_t.items()}))/tm**(4*maximum)
    return sub(f.numerator())/sub(f.denominator())


def run(max_states=100000):
    store=Store(DEFAULT_DB);started=time.time()
    operator=json.loads((ROOT/'aj/data/six_three_unboil_8e74e05bc0437ba5.json').read_text())
    sources={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
             for name in ('six_three_exact_direct.py','relative_fusion.py','fusion_tangle.py','figure_eight_formal_residual.py','le_geometry.py','slide_geometry.py')}
    sources['recoupling.py']=hashlib.sha256((ROOT/'skein/recoupling.py').read_bytes()).hexdigest()
    design={'schema':'six-three-generic-unboiled-P12-empty-v1','operator_sha256':digest(operator),
            'operator_order':operator['recovered_order'],'presentation':[13,5],
            'coefficient_conversion':'q=t^-4, x=M^2','boundary_convention':'mu=-M, outward boundary',
            'sources':sources,'longitude_matrix_input':False,'Jones_values_used':False}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    print('EXACT DIRECT TASK',task,flush=True)
    Y=PolynomialRing(FM,'y');y=Y.gen();xm=-(M+1/M);mu=-M
    curves={'U':peripheral(13,5,0)[0],'V':peripheral(13,5,1)[0]}
    curves.update(dict(zip(('left','right'),slide(13,5))))
    framings={name:int(product_jet(p,0)[1](x=-2,y=-2)/6)+(name=='V') for name,p in curves.items()}
    dependencies={};kernels={};ordinary={}
    def decode_raw(raw):return sum((FM(c)*tm**e*xm**a*y**b for e,a,b,c in raw),Y(0))
    def colored_kernel(name,j):
        if (name,j) in kernels:return kernels[name,j]
        cached=store.get(task,'kernel',f'{name}:{j}')
        if cached is not None:
            out=Y(list(map(FM,cached['coefficients'])))
            dependencies.update(cached['dependencies']);kernels[name,j]=out
            return out
        local_dependencies={}
        annulus_certificate(curves[name],j)
        # Previously computed ordinary kernels give exact colored insertions.
        rawrefs=[store.get(RUN,'reconstruction',f'{name}:{j-2*k}') for k in range(j//2+1)]
        if all(ref is not None and store.get(ref['task'],'result',0) is not None for ref in rawrefs):
            out=Y(0)
            for k,ref in enumerate(rawrefs):
                raw=store.get(ref['task'],'result',0)
                out+=(-1)**k*binomial(j-k,k)*decode_raw(raw)
                local_dependencies[f'existing:{name}:{j-2*k}']={'task':ref['task'],'sha256':digest(raw)}
        else:
            links=[as_curve(curves[name])]+(basis(1) if j else [])
            colors=[1]+([j] if j else [])
            spec={'schema':'six-three-formal-colored-kernel-v1','name':name,'color':j,
                  'geometry':diagram_record(links),'colors':colors,'sources':{k:v for k,v in sources.items() if k in ('relative_fusion.py','fusion_tangle.py','le_geometry.py','recoupling.py')}}
            key=digest(spec);store.put(key,'input',0,spec)
            result=store.get(key,'result',0)
            if result is None:
                print('EXACT KERNEL START',name,j,key,flush=True)
                value,stats=evaluate(links,colors,progress=True,store=store,task=key,max_states=max_states)
                result={'polynomial':encode_poly(value),'stats':stats};store.put(key,'result',0,result)
            local_dependencies[f'fused:{name}:{j}']={'task':key,'sha256':digest(result)}
            formal=decode_poly(result['polynomial']);out=Y(0)
            for (a,b,d),co in formal.dict().items():
                c=FM(co.numerator()(tm))/FM(co.denominator()(tm));out+=c*xm**(a+b)*y**d
        if name in ('U','V'):out*=(-tm**3)**(-framings[name])
        kernels[name,j]=out;dependencies.update(local_dependencies)
        store.put(task,'kernel',f'{name}:{j}',{'coefficients':list(map(str,out.list())),'dependencies':local_dependencies})
        print('EXACT KERNEL READY',name,j,'degree',out.degree(),'seconds',round(time.time()-started,2),flush=True)
        return out
    def ordinary_slide(name,j):
        if (name,j) not in ordinary:
            out=colored_kernel(name,j)
            for k in range(1,j//2+1):out-=(-1)**k*binomial(j-k,k)*ordinary_slide(name,j-2*k)
            ordinary[name,j]=out
        return ordinary[name,j]
    rows={}
    def row(degree):
        if degree not in rows:
            j=degree-7;p=ordinary_slide('right',j)-ordinary_slide('left',j)
            if p.degree()!=degree:raise ValueError('wrong slide pivot degree')
            rows[degree]=p/p.leading_coefficient()
            store.put(task,'slide',degree,{'coefficients':list(map(str,rows[degree].list()))})
        return rows[degree]
    print('TRANSPORT fixed operator coefficients',flush=True)
    coefficients=[transport(c) for c in operator['recovered_monic_coefficients']]
    store.put(task,'operator',0,list(map(str,coefficients)))
    rank=7;d=len(coefficients)-1;S=[Y(1),y]
    for j in range(2,rank):S.append(y*S[-1]-S[-2])
    ratio=-(tm**-2*M-tm**2/M)/(M-1/M)
    w=Y(shift(coefficients[-1],-d));steps=[]
    for step,i in enumerate(reversed(range(d))):
        previous=store.get(task,'horner_step',step)
        if previous is not None:
            w=sum((FM(c)*y**j for j,c in enumerate(previous['output'])),Y(0));steps.append(previous)
            print('REUSED exact Horner step',step,flush=True);continue
        remainder=w;fused=[FM(0)]*rank
        for j in reversed(range(rank)):
            fused[j]=remainder[j];remainder-=fused[j]*S[j]
        if remainder:raise ValueError('colored basis conversion failed')
        fused=list(map(shift,fused));uv={}
        for name in ('U','V'):
            uv[name]=sum((c*colored_kernel(name,j) for j,c in enumerate(fused) if c),Y(0))
        image=(tm*uv['V']-uv['U']/mu)/(mu-1/mu)/ratio;w=image;reductions=[]
        while w.degree()>=rank:
            n=w.degree();c=w[n];reductions.append([int(n),str(c)]);w-=c*row(n)
        w+=shift(coefficients[i],-i)
        result={'operator_index':i,'shifted_colored_weights':list(map(str,fused)),
                'combined_unreduced':list(map(str,image.list())),'reductions':reductions,
                'output':[str(w[j]) for j in range(rank)]}
        store.put(task,'horner_step',step,result);steps.append(result)
        print('EXACT HORNER',step+1,'/',d,'zero coordinates',[not w[j] for j in range(rank)],flush=True)
    result={'task':task,'design':design,'zero':not w,'residual':[str(w[j]) for j in range(rank)],
            'horner_steps':steps,'dependencies':dependencies,'kernel_dependencies':{slot:digest(store.get(task,'kernel',slot)) for slot in store.slots(task,'kernel')},'longitude_matrix_constructed':False,
            'generic_empty_skein_identity':not w,'lean_certified':False,
            'actual_J_annihilation_proved':False,'scope':'exact algebraic skein identity; conventions/geometric correspondence require independent replay'}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_exact_direct',result),flush=True)
    return result

if __name__=='__main__':run()
