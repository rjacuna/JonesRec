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
from fusion_block_loop import apply_loop,colored_weight
from punctured_fusion import compile_morse
from le_geometry import peripheral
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


def run(a=4,b=3,prime=1000003,parameter=2,max_states=None,diagram=None):
    started=time.time();store=Store(DEFAULT_DB)
    if not 0<=b<=a:raise ValueError('inadmissible puncture point')
    field,A=specialize_rules(prime,parameter)
    if diagram is None:
        diagram=compile_morse([peripheral(13,5,0)[0]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
    for n in range(1,2*a+2*diagram['peak_objects']+4):
        if not KL.qint(n):raise ValueError('vanishing projector denominator')
    files=['six_three_modular_moments.py','fusion_block_loop.py','punctured_fusion.py','mixed_fusion_tree.py']
    design={'schema':'six-three-modular-core-moments-v1','prime':prime,'parameter':parameter,
            'punctures':[a,a,2*b],'diagram':diagram,'original_framing':-9,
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
    moments=P(values.get((2*b,),0))*(-A**3)**(-9-diagram['writhes'][0])
    colored=[sum(c*colored_weight(j,d) for d,c in moments.dict().items()) for j in range(7)]
    checked=[]
    for path in (ROOT/'aj/data').glob('six_three_core_moments_*.json'):
        reference=json.loads(path.read_text())
        if reference['design']['punctures']!=[a,a,2*b]:continue
        expected=[exact_to_field(c,field,A) for c in reference['colored_pairings']]
        if colored!=expected:raise ValueError('independent exact geometric pairing disagrees')
        checked.append({'file':path.name,'sha256':digest(reference)})
    result={'design':design,'task':task,'moments':[[int(d),int(c)] for d,c in sorted(moments.dict().items())],
            'colored_pairings':list(map(int,colored)),'peak_states':peak,'exact_reference_checks':checked,
            'elapsed_seconds':time.time()-started,'generic_quantum_certificate':False}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_modular_moments',result),'seconds',round(time.time()-started,2),flush=True)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--a',type=int,default=4);parser.add_argument('--b',type=int,default=3)
    parser.add_argument('--prime',type=int,default=1000003);parser.add_argument('--parameter',type=int,default=2)
    parser.add_argument('--max-states',type=int,default=None)
    args=parser.parse_args();run(**vars(args))
