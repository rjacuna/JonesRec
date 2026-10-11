"""Compute the first actual P12-on-empty Horner step from completed geometry."""
import hashlib,json
from pathlib import Path
from sage.all import GF,PolynomialRing
from six_three_direct_unboiled import direct_horner,rational_transport,U_PATH,SLIDES_PATH,OP_PATH
from six_three_modular_moments import specialize_rules
from six_three_fused_slide import reconstruct
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run():
    store=Store(DEFAULT_DB);reference=json.loads(U_PATH.read_text());slides=json.loads(SLIDES_PATH.read_text());operator=json.loads(OP_PATH.read_text())
    prime=reference['design']['prime'];parameter=reference['design']['parameter'];field,A=specialize_rules(prime,parameter)
    vnodes={}
    for path in (ROOT/'aj/data').glob('six_three_V_moments_*.json'):
        data=json.loads(path.read_text());d=data['design'];a,aa,c=d['punctures']
        if d['prime']==prime and d['parameter']==parameter:vnodes[a,c//2]=data
    values={'U':{},'V':{}};dependencies={}
    for a in range(13):
        xa=-(A**(2*a+2)+A**(-2*a-2))
        for b in range(a+1):
            ref=reference['moment_dependencies'][f'{a}:{b}'];unode=store.get(ref['task'],'result',0);vnode=vnodes[a,b]
            if digest(unode)!=ref['sha256']:raise ValueError('U binding mismatch')
            values['U'][a,b]=field(unode['colored_pairings'][0]);values['V'][a,b]=field(vnode['colored_pairings'][0])/xa
            dependencies[f'V:{a}:{b}']={'task':vnode['task'],'sha256':digest(vnode)}
    FP=PolynomialRing(field,'M');F=FP.fraction_field();M=F.gen();Y=PolynomialRing(F,'y');y=Y.gen();xm=-(M+1/M)
    kernels={};raw={}
    for name in ('U','V'):
        p=reconstruct(values[name],12);raw[name]=list(map(str,p.list()))
        image=sum(F(c(u=xm**2))*y**j for j,c in enumerate(p))
        if name=='V':image*=xm
        kernels[name,0]=image*(-A**3)**(9 if name=='U' else 8)
    X=PolynomialRing(field,'u');YS=PolynomialRing(X,'y');rows={}
    for j in range(6):
        p=YS(slides['rows'][f'right:{j}'])-YS(slides['rows'][f'left:{j}'])
        row=sum(F(c(u=xm**2))*y**k for k,c in enumerate(p));rows[7+j]=row/row.leading_coefficient()
    a11=rational_transport(operator['recovered_monic_coefficients'][11],F,A,M)
    shifted=a11.numerator()(A**22*M)/a11.denominator()(A**22*M)
    w,steps=direct_horner([shifted,F(1)],kernels,rows,A,F,M)
    steps[0]['operator_index']=11
    design={'schema':'six-three-fixed-P12-first-Horner-v1','operator_sha256':digest(operator),
            'U_receipt_sha256':digest(reference),'slide_receipt_sha256':digest(slides),'prime':prime,'parameter':parameter,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    task=digest(design)
    result={'task':task,'design':design,'step':steps[0],'raw_color_zero':raw,'V_dependencies':dependencies,
            'completed_Horner_steps':1,'total_Horner_steps':12,'generic_identity_proved':False,'annihilation_proved':False}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_direct_first_step',result),flush=True)
    return result

if __name__=='__main__':run()
