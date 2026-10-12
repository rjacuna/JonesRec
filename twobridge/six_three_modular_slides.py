"""Finite-field geometric core moments for H-guided Newton certificates.

Every task binds the field, parameter, diagram and source hashes. This is
a separate process-local specialization of the KL rules; it never changes
the exact workers or their immutable tasks. Polynomial coordinates are
reconstructed from a proved cut bound, not from Jones-color prefixes.
"""
import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path

from sage.all import GF,PolynomialRing
from mixed_fusion_tree import KL,cup,cap,act,exchange_block
from fusion_block_loop import colored_weight

def apply_loop(colors,vector,p,length,weight):
    if length!=2:raise ValueError("two-object slide core required")
    if p==0:return {s:v*weight(s[0]) for s,v in vector.items()}
    out={};a,b=colors[p:p+2]
    for state,value in vector.items():
        prefix=state[:p-1];suffix=state[p:];i=state[p-1]
        u=prefix[-1] if prefix else colors[0];j=suffix[0]
        for e in range(abs(a-b),a+b+1,2):
            if not KL.admissible(u,e,j):continue
            c=KL.recouple(u,a,i,b,j,e)*weight(e)
            if not c:continue
            for k in range(abs(u-a),u+a+1,2):
                if not KL.admissible(k,b,j):continue
                cc=c*KL.recouple(a,b,e,j,u,k)
                if cc:
                    key=prefix+(k,)+suffix
                    out[key]=out.get(key,KL.R(0))+value*cc
    return {s:v for s,v in out.items() if v}

from punctured_fusion import compile_morse
from slide_geometry import slide
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export

EXACT_RING=KL.R


def specialize_rules(prime,parameter):
    """Only the calling process owns these caches and module globals."""
    field=GF(prime);value=field(parameter)
    if not value or value**4==1:raise ValueError('singular KL parameter')
    for name in ('qint','qfact','Delta','theta','tet_kl','recouple','twist'):
        getattr(KL,name).cache_clear()
    exchange_block.cache_clear()
    KL.R,KL.A=field,value
    return field,value


def exact_to_field(text,field,parameter):
    value=EXACT_RING(text)
    def ev(p):return sum(field(c)*parameter**int(i) for i,c in p.dict().items())
    denominator=ev(value.denominator())
    if not denominator:raise ValueError('exact reference has a pole at this parameter')
    return ev(value.numerator())/denominator


def run(a=4,b=3,prime=1000003,parameter=2,max_states=None,diagram=None,side="left"):
    started=time.time();store=Store(DEFAULT_DB)
    if not 0<=b<=a:raise ValueError('inadmissible puncture point')
    field,A=specialize_rules(prime,parameter)
    if diagram is None:
        diagram=compile_morse([slide(13,5)[0 if side=="left" else 1]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
    for n in range(1,2*a+2*diagram['peak_objects']+4):
        if not KL.qint(n):raise ValueError('vanishing projector denominator')
    files=['six_three_modular_slides.py','fusion_block_loop.py','punctured_fusion.py','mixed_fusion_tree.py']
    design={'schema':'six-three-modular-slide-moments-v1','prime':prime,'parameter':parameter,
            'punctures':[a,a,2*b],'diagram':diagram,'original_framing':-3,'side':side,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in files},
            'KL_source':hashlib.sha256((ROOT/'skein/recoupling.py').read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,a,b,flush=True);return old
    P=PolynomialRing(field,'w');w=P.gen();boundary=(a,a);values={(2*b,):P(1)}
    start=0;peak=1
    slots=store.slots(task,'modular_moments_frontier')
    if slots:
        saved=store.get(task,'modular_moments_frontier',max(map(int,slots)))
        start=saved['layer'];boundary=tuple(saved['boundary']);peak=saved['peak']
        values={tuple(state):P({int(j):field(c) for j,c in rows}) for state,rows in saved['vector']}
    def save(layer):
        store.put(task,'modular_moments_frontier',layer,{'layer':layer,'boundary':list(boundary),'peak':peak,
            'vector':[[list(state),[[int(j),int(c)] for j,c in sorted(v.dict().items())]] for state,v in sorted(values.items())]})
    print('TASK',task,'node',a,b,'start',start,flush=True)
    for n,event in enumerate(diagram['instructions'][start:],start):
        kind,*args=event
        if kind=='cup':boundary,values=cup(boundary,values,args[0],1)
        elif kind=='cap':boundary,values=cap(boundary,values,args[0])
        elif kind=='crossing':boundary,values=act(boundary,values,*args)
        else:values=apply_loop(boundary,values,*args,weight=lambda d:w**d)
        peak=max(peak,len(values))
        if max_states is not None and len(values)>max_states:
            save(n+1);raise RuntimeError('modular moment state guard; complete checkpoint saved')
        if (n+1)%40==0:save(n+1)
    if boundary!=(a,a) or set(values)-{(2*b,)}:raise ValueError('relative closure mismatch')
    save(len(diagram['instructions']))
    moments=P(values.get((2*b,),0))*(-A**3)**(-3-diagram['writhes'][0])
    colored=[sum(c*colored_weight(j,d) for d,c in moments.dict().items()) for j in range(12)]
    checked=[]
    result={'design':design,'task':task,'moments':[[int(d),int(c)] for d,c in sorted(moments.dict().items())],
            'colored_pairings':list(map(int,colored)),'peak_states':peak,'exact_reference_checks':checked,
            'elapsed_seconds':time.time()-started,'generic_quantum_certificate':False}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_modular_slide_moments',result),'seconds',round(time.time()-started,2),flush=True)
    return result


def reconstruct_slides(prime=1000003,parameter=2):
    from six_three_fused_slide import reconstruct,cut_bound
    from fusion_tangle import annular_basis_matrix
    from six_three_trace_inputs import RUN
    store=Store(DEFAULT_DB);field=GF(prime);A=field(parameter)
    allrows={};deps={}
    for side,curve in zip(('left','right'),slide(13,5)):
        diagram=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
        base=sum(cut_bound(curve))//2;maximum=base+11;values={}
        for a in range(maximum+1):
            for b in range(a+1):
                node=run(a,b,prime,parameter,diagram=diagram,side=side)
                values[a,b]=list(map(field,node['colored_pairings']))
                deps[f'{side}:{a}:{b}']={'task':node['task'],'sha256':digest(node)}
            print('SLIDE MILESTONE',side,a,flush=True)
        colored=[]
        for j in range(12):
            degree=base+j
            poly=reconstruct({key:row[j] for key,row in values.items() if key[0]<=degree},degree)
            for (a,b),row in values.items():
                ux=(A**(2*a+2)+A**(-2*a-2))**2
                yy=-(A**(4*b+2)+A**(-4*b-2))
                if poly(y=yy)(u=ux)!=row[j]:raise ValueError('slide interpolation failed')
            colored.append(poly)
        change=annular_basis_matrix(12,field).inverse()
        ordinary=[sum(colored[i]*change[i,j] for i in range(12)) for j in range(12)]
        Y=ordinary[0].parent();u=Y.base_ring().gen();y=Y.gen()
        for j,p in enumerate(ordinary):
            if j<6:
                ref=store.get(RUN,'reconstruction',f'{side}:{j}')
                raw=store.get(ref['task'],'result',0)
                expected=sum(field(c)*A**e*u**(i//2)*y**k for e,i,k,c in raw)
                if p!=expected:raise ValueError(f'independent slide mismatch {side}:{j}')
            allrows[f'{side}:{j}']=str(p)
    result={'prime':prime,'parameter':parameter,'rows':allrows,'dependencies':deps,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'independent_whole_slide_checks':12,'generic_quantum_certificate':False}
    task=digest(result);store.put(task,'result',0,result)
    result=dict(result,task=task)
    print('SLIDES SAVED',immutable_export('six_three_modular_slides',result),flush=True)
    return result

if __name__=='__main__':reconstruct_slides()
