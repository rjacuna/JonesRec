"""Apply the fixed H-unboiled P12 to empty by combined colored-kernel Horner.

No longitude matrix is constructed or read by this algorithm. Existing U
moment tasks and slides are reused; the missing V geometry is evaluated by
6j fusion. This first run is over GF(p)(M), not a generic quantum proof.
"""
import hashlib,json,time
from pathlib import Path
from fractions import Fraction
from sage.all import GF,PolynomialRing
from six_three_V_moments import run as V_moments
from six_three_modular_moments import specialize_rules
from six_three_fused_slide import reconstruct
from six_three_unboil import K as QX
from le_geometry import peripheral
from punctured_fusion import compile_morse
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export

U_PATH=ROOT/'aj/data/six_three_modular_complete_trace_ec7fb0c89dcc7b2d.json'
SLIDES_PATH=ROOT/'aj/data/six_three_modular_slides_053f257fd90c57dd.json'
OP_PATH=ROOT/'aj/data/six_three_unboil_8e74e05bc0437ba5.json'


def rational_transport(text,F,A,M):
    f=QX(text)
    def ev(p):return sum(F(c)*A**(-4*i)*M**(2*j) for (i,j),c in p.dict().items())
    denominator=ev(f.denominator())
    if not denominator:raise ValueError('operator denominator vanishes identically at this parameter')
    return ev(f.numerator())/denominator


def direct_horner(coefficients,kernels,rows,A,F,M,store=None,task=None):
    """Combine weighted colored kernels before reduction; never assemble E."""
    Y=PolynomialRing(F,'y');y=Y.gen();rank=7;d=len(coefficients)-1
    S=[Y(1),y]
    for j in range(2,rank):S.append(y*S[-1]-S[-2])
    def shift(c,power=1):
        c=F(c);point=A**(-2*power)*M
        return c.numerator()(point)/c.denominator()(point)
    mu=-M;ratio=-(A**-2*M-A**2/M)/(M-1/M)
    w=Y(shift(coefficients[-1],-d));steps=[]
    for step,i in enumerate(reversed(range(d))):
        remainder=w;fused=[F(0)]*rank
        for j in reversed(range(rank)):
            fused[j]=remainder[j];remainder-=fused[j]*S[j]
        if remainder:raise ValueError('colored basis conversion failed')
        fused=[shift(c) for c in fused]
        u=sum((c*kernels['U',j] for j,c in enumerate(fused) if c),Y(0))
        v=sum((c*kernels['V',j] for j,c in enumerate(fused) if c),Y(0))
        image=(A*v-u/mu)/(mu-1/mu)/ratio;w=image;reductions=[]
        while w.degree()>=rank:
            n=w.degree();co=w[n]
            if n not in rows:raise ValueError('missing independently evaluated slide degree')
            reductions.append([int(n),str(co)]);w-=co*rows[n]
        w+=shift(coefficients[i],-i)
        record={'operator_index':i,'shifted_colored_weights':list(map(str,fused)),
                'combined_unreduced':list(map(str,image.list())),
                'slide_reductions':reductions,'output':[str(w[j]) for j in range(rank)]}
        if store:store.put(task,'horner_step',step,record)
        steps.append(record);print('DIRECT HORNER',step+1,'/',d,'zero coordinates',[not w[j] for j in range(rank)],flush=True)
    return w,steps


def run():
    started=time.time();store=Store(DEFAULT_DB)
    u_receipt=json.loads(U_PATH.read_text());slides=json.loads(SLIDES_PATH.read_text());operator=json.loads(OP_PATH.read_text())
    prime=u_receipt['design']['prime'];parameter=u_receipt['design']['parameter'];field=GF(prime);A=field(parameter)
    design={'schema':'six-three-fixed-unboiled-P12-empty-v1','prime':prime,'parameter':parameter,
            'operator_receipt_sha256':digest(operator),'U_node_provenance_sha256':digest(u_receipt),
            'slide_receipt_sha256':digest(slides),'presentation':[13,5],
            'operator_order':operator['recovered_order'],'operator_variable_conversion':'q=A^-4, x=M^2',
            'meridian':'-(M+M^-1)','longitude_convention':'outward boundary, mu=-M; same formula as certified 4_1',
            'longitude_matrix_input':False,'Jones_color_probes':False,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('six_three_direct_unboiled.py','six_three_V_moments.py','six_three_fused_slide.py','fusion_block_loop.py')}}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    print('DIRECT TASK',task,flush=True)
    diagram=compile_morse([peripheral(13,5,1)[0]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
    values={'U':{},'V':{}};dependencies={}
    for a in range(19):
        xa=-(A**(2*a+2)+A**(-2*a-2))
        if not xa:raise ValueError('odd-meridian reconstruction node is zero')
        for b in range(a+1):
            ref=u_receipt['moment_dependencies'][f'{a}:{b}'];unode=store.get(ref['task'],'result',0)
            if digest(unode)!=ref['sha256']:raise ValueError('U moment binding mismatch')
            vnode=V_moments(a,b,prime,parameter,diagram=diagram)
            values['U'][a,b]=list(map(field,unode['colored_pairings']))
            values['V'][a,b]=[field(c)/xa for c in vnode['colored_pairings']]
            dependencies[f'V:{a}:{b}']={'task':vnode['task'],'sha256':digest(vnode)}
        store.put(task,'milestone',a,{'completed_V_nodes':len(values['V'])})
        print('DIRECT V MILESTONE',a,'nodes',len(values['V']),flush=True)
    specialize_rules(prime,parameter)
    FP=PolynomialRing(field,'M');F=FP.fraction_field();M=F.gen();Y=PolynomialRing(F,'y');y=Y.gen();xm=-(M+1/M)
    kernels={}
    for side in ('U','V'):
        for j in range(7):
            D=12+j;p=reconstruct({key:row[j] for key,row in values[side].items() if key[0]<=D},D)
            for (a,b),row in values[side].items():
                ux=(A**(2*a+2)+A**(-2*a-2))**2;yy=-(A**(4*b+2)+A**(-4*b-2))
                if p(y=yy)(u=ux)!=row[j]:raise ValueError('extra coordinate check failed')
            image=sum(F(c(u=xm**2))*y**k for k,c in enumerate(p))
            if side=='V':image*=xm
            kernels[side,j]=image*(-A**3)**(9 if side=='U' else 8)
    X=PolynomialRing(field,'u');YS=PolynomialRing(X,'y')
    rows={}
    for j in range(12):
        p=YS(slides['rows'][f'right:{j}'])-YS(slides['rows'][f'left:{j}'])
        row=sum(F(c(u=xm**2))*y**k for k,c in enumerate(p));rows[7+j]=row/row.leading_coefficient()
    coefficients=[rational_transport(c,F,A,M) for c in operator['recovered_monic_coefficients']]
    store.put(task,'prepared',0,{'coefficients':list(map(str,coefficients)),
        'colored_kernels':{f'{side}:{j}':list(map(str,p.list())) for (side,j),p in kernels.items()},
        'slides':{str(k):list(map(str,p.list())) for k,p in rows.items()},'dependencies':dependencies})
    residual,steps=direct_horner(coefficients,kernels,rows,A,F,M,store,task)
    result={'task':task,'design':design,'residual':[str(residual[j]) for j in range(7)],'zero':not residual,
            'whole_rational_M_identity_checked':True,'horner_steps':steps,'V_dependencies':dependencies,
            'generic_quantum_peripheral_membership_proved':False,'actual_J_annihilation_proved':False,
            'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_direct_unboiled',result),flush=True)
    return result

if __name__=='__main__':run()
