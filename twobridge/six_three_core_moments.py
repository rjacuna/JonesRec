"""Evaluate all colored core insertions in one fusion contraction.

At the core slice, recouple the four enclosed objects and insert w^d in
channel d. The final polynomial sum W_d*w^d gives every colored insertion
by replacing w^d with S_j(-A^(2d+2)-A^(-2d-2)). This also evaluates any
fixed weighted core polynomial without computing a longitude matrix.
"""
import argparse,hashlib,time
from fractions import Fraction as F
from pathlib import Path
from sage.all import PolynomialRing
from mixed_fusion_tree import KL,cup,cap,act
from fusion_block_loop import apply_loop,colored_weight
from punctured_fusion import compile_morse
from le_geometry import peripheral
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,polynomial
from six_three_trace_inputs import RUN
from figure_eight_pipeline import immutable_export

REFERENCE='5a3f927418137b6a84074b33d1da640c0310fde8e8ca6d694aaf55b6d9b492bb'


def run(a=0,b=0,max_states=None):
    started=time.time();store=Store(DEFAULT_DB)
    if not 0<=b<=a:raise ValueError('inadmissible test point')
    diagram=compile_morse([peripheral(13,5,0)[0]],horizontal_shear=F(10),loop_slice=F(1,2))
    design={'schema':'six-three-four-object-core-moments-v1','diagram':diagram,
            'punctures':[a,a,2*b],'core_framing':0,'peripheral_surface_framing':-9,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('six_three_core_moments.py','fusion_block_loop.py',
                                    'punctured_fusion.py','mixed_fusion_tree.py')}}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    P=PolynomialRing(KL.R,'w');w=P.gen();boundary=(a,a);values={(2*b,):P(1)}
    start=0;peak=1
    slots=store.slots(task,'fusion_moments')
    if slots:
        point=store.get(task,'fusion_moments',max(map(int,slots)))
        start=point['layer'];boundary=tuple(point['boundary']);peak=point['peak']
        values={tuple(s):P(v) for s,v in point['vector']}
    def save(layer):
        store.put(task,'fusion_moments',layer,{'layer':layer,'boundary':list(boundary),
            'peak':peak,'vector':[[list(s),str(v)] for s,v in sorted(values.items())]})
    print('TASK',task,'point',a,b,'events',len(diagram['instructions']),
          'peak objects',diagram['peak_objects'],'start',start,flush=True)
    for n,event in enumerate(diagram['instructions'][start:],start):
        kind,*args=event
        if kind=='cup':boundary,values=cup(boundary,values,args[0],1)
        elif kind=='cap':boundary,values=cap(boundary,values,args[0])
        elif kind=='crossing':boundary,values=act(boundary,values,*args)
        else:
            values=apply_loop(boundary,values,*args,weight=lambda d:w**d)
            print('inserted diagonal core at',n,'states',len(values),flush=True)
        peak=max(peak,len(values))
        if max_states is not None and len(values)>max_states:
            save(n+1);raise RuntimeError('moment frontier guard reached; full checkpoint saved')
        if (n+1)%20==0:save(n+1)
    if boundary!=(a,a) or set(values)-{(2*b,)}:raise ValueError('invalid relative closure')
    save(len(diagram['instructions']))
    moments=P(values.get((2*b,),0))*(-KL.A**3)**(-9-diagram['writhes'][0])
    colored=[sum(co*colored_weight(j,d) for d,co in moments.dict().items()) for j in range(7)]
    ref=store.get(RUN,'reconstruction','U:0')
    raw=polynomial(store.get(ref['task'],'result',0))
    xx=-(KL.A**(2*a+2)+KL.A**(-2*a-2));yy=-(KL.A**(4*b+2)+KL.A**(-4*b-2))
    from quantum_longitude import K,t,x
    def specialize(c):
        c=K(c)
        def ev(p):return sum(KL.R(v)*KL.A**i*xx**j for (i,j),v in p.dict().items())
        return ev(c.numerator())/ev(c.denominator())
    expected=sum(specialize(c)*yy**j for j,c in enumerate(raw))
    if colored[0]!=expected:raise ValueError('independent U-on-empty coordinate pairing failed')
    old=store.get(REFERENCE,'pairing',f'{a}:{b}')
    if old is not None and colored[1]!=KL.R(old['value']):
        raise ValueError('independent explicit colored-core pairing failed')
    result={'design':design,'task':task,'moments':[[int(d),str(c)] for d,c in sorted(moments.dict().items())],
            'colored_pairings':list(map(str,colored)),'peak_fusion_states':peak,
            'U0_independent_exact_pairing_matches':True,'U1_independent_exact_pairing_matches':old is not None,
            'elapsed_seconds':time.time()-started,'peripheral_PChat_computed':False,
            'full_longitude_matrix_computed':False,'actual_C_annihilation_proved':False}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_core_moments',result),flush=True)
    print('PASS all seven colored insertions from one contraction; peak',peak,
          'seconds',round(time.time()-started,2),flush=True)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--a',type=int,default=0);parser.add_argument('--b',type=int,default=0)
    parser.add_argument('--max-states',type=int,default=None)
    args=parser.parse_args();run(args.a,args.b,args.max_states)
