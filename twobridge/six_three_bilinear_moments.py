"""Meet at the colored core using the pivotal fusion-basis pairing.

Contract scalar coefficients from both ends, insert the diagonal core once,
and pair with the exact Gram weights. No core polynomial traverses the
long suffix. Check against previously completed one-direction contractions.
"""
import hashlib,json,time
from pathlib import Path
from fractions import Fraction
from sage.all import PolynomialRing
from six_three_modular_moments import specialize_rules
from mixed_fusion_tree import KL
from fusion_bilinear import norm,step
from fusion_block_loop import apply_loop,colored_weight
from punctured_fusion import compile_morse
from le_geometry import peripheral
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run(a=4,b=3,slope=1,prime=1000003,parameter=2,max_states=None):
    started=time.time();store=Store(DEFAULT_DB);field,A=specialize_rules(prime,parameter);norm.cache_clear()
    diagram=compile_morse([peripheral(13,5,slope)[0]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
    for n in range(1,2*a+2*diagram['peak_objects']+4):
        if not KL.qint(n):raise ValueError('vanishing KL denominator')
    design={'schema':'six-three-bilinear-core-moments-v1','punctures':[a,a,2*b],'slope':slope,
            'prime':prime,'parameter':parameter,'diagram':diagram,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('six_three_bilinear_moments.py','fusion_bilinear.py','fusion_block_loop.py','mixed_fusion_tree.py','punctured_fusion.py')},
            'KL_source':hashlib.sha256((ROOT/'skein/recoupling.py').read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:return old
    print('BILINEAR TASK',task,'point',a,b,'slope',slope,flush=True)
    indices=[i for i,e in enumerate(diagram['instructions']) if e[0]=='block_loop']
    if len(indices)!=1:raise ValueError('one annular core required')
    cut=indices[0];peak=1
    def contract(events,side,reverse):
        nonlocal peak
        boundary=(a,a);values={(2*b,):field(1)};start=0
        slots=store.slots(task,side)
        if slots:
            saved=store.get(task,side,max(map(int,slots)));start=saved['count'];boundary=tuple(saved['boundary'])
            values={tuple(s):field(c) for s,c in saved['vector']};peak=max(peak,saved['peak'])
        def save(n):
            store.put(task,side,n,{'count':n,'boundary':list(boundary),'vector':[[list(s),int(c)] for s,c in sorted(values.items())],'peak':peak})
        for n,event in enumerate(events[start:],start):
            boundary,values=step(boundary,values,event,reverse=reverse);peak=max(peak,len(values))
            if max_states is not None and len(values)>max_states:save(n+1);raise RuntimeError('bilinear fusion guard; full frontier saved')
            if (n+1)%40==0:save(n+1)
        save(len(events));return boundary,values
    left,forward=contract(diagram['instructions'][:cut],'forward',False)
    right,backward=contract(list(reversed(diagram['instructions'][cut+1:])),'backward',True)
    if left!=right:raise ValueError('fusion cut boundary mismatch')
    P=PolynomialRing(field,'w');w=P.gen()
    inserted=apply_loop(left,{s:P(c) for s,c in forward.items()},*diagram['instructions'][cut][1:],weight=lambda d:w**d)
    scalar=sum((value*backward.get(s,0)*norm(left,s) for s,value in inserted.items() if s in backward),P(0))
    scalar/=norm((a,a),(2*b,));scalar*=(-A**3)**(-9-diagram['writhes'][0])
    colored=[sum(c*colored_weight(j,d) for d,c in scalar.dict().items()) for j in range(7)]
    # Both orientations have raw original framing -9.
    reference_pattern='six_three_V_moments_*.json' if slope else 'six_three_modular_moments_*.json'
    checks=[]
    for path in (ROOT/'aj/data').glob(reference_pattern):
        reference=json.loads(path.read_text());d=reference['design']
        if d['punctures']!=[a,a,2*b] or d['prime']!=prime or d['parameter']!=parameter:continue
        if list(map(int,colored))!=reference['colored_pairings']:raise ValueError('one-direction fusion comparison failed')
        checks.append({'file':path.name,'sha256':digest(reference)})
    result={'task':task,'design':design,'colored_pairings':list(map(int,colored)),
            'moments':[[int(d),int(c)] for d,c in sorted(scalar.dict().items())],
            'one_direction_checks':checks,'peak_states':peak,'elapsed_seconds':time.time()-started,
            'generic_quantum_certificate':False}
    store.put(task,'result',0,result);print('SAVED',immutable_export('six_three_bilinear_moments',result),'seconds',round(time.time()-started,2),flush=True)
    return result

if __name__=='__main__':run()
