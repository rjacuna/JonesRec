"""Check the fixed unboiled P12 on the actual classical empty-skein action.

This is an independent convention check at t=-1 only, not the quantum claim.
"""
import json,hashlib,time
from pathlib import Path
from sage.all import QQ,PolynomialRing
from six_three_unboil import K as QX
from six_three_trace_inputs import RUN
from k811_longitude_first_jet import product_jet
from le_geometry import peripheral
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run():
    started=time.time();store=Store(DEFAULT_DB)
    source=json.loads((ROOT/'aj/data/six_three_unboil_8e74e05bc0437ba5.json').read_text())
    refs={name:store.get(RUN,'reconstruction',f'{name}:0') for name in ('left','right','U')}
    design={'schema':'six-three-fixed-P12-exact-classical-check-v2','operator_sha256':digest(source),'references':refs,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest() for name in ('six_three_direct_classical_check.py','k811_longitude_first_jet.py','bracket_first_jet.py','le_geometry.py')}}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:return old
    R=PolynomialRing(QQ,'M');F=R.fraction_field();M=F.gen();Y=PolynomialRing(F,'y');y=Y.gen();xm=-(M+1/M)
    dependencies={}
    def raw(name):
        ref=store.get(RUN,'reconstruction',f'{name}:0');data=store.get(ref['task'],'result',0)
        dependencies[name]={'task':ref['task'],'sha256':digest(data)}
        return sum(F(c)*QQ(-1)**int(e)*xm**a*y**b for e,a,b,c in data)
    g=raw('right')-raw('left')
    if g.parent()!=Y:raise TypeError('classical coefficient ring is not exact QQ(M)[y]')
    g/=g.leading_coefficient();U=raw('U')%g
    p0,_=product_jet(peripheral(13,5,1)[0],0)
    V=sum(F(c)*xm**a*y**b for (a,b),c in p0.dict().items())%g
    mu=-M;E=(V+U/mu)/(mu-1/mu)
    coefficients=[]
    for text in source['recovered_monic_coefficients']:
        f=QX(text)
        def ev(p):
            grouped={}
            for (i,j),c in p.dict().items():grouped[2*j]=grouped.get(2*j,QQ(0))+c
            return F(R(grouped))
        den=ev(f.denominator())
        if not den:raise ValueError('unboiled coefficient has an uncancelled q=1 pole')
        coefficients.append(ev(f.numerator())/den)
    power=Y(1);result=Y(0)
    for i,c in enumerate(coefficients):
        result+=c*power;power=(E*power)%g
        print('EXACT CLASSICAL POWER',i,flush=True)
    result%=g
    record={'task':task,'design':design,'schema':'six-three-unboiled-P12-classical-empty-check-v1','operator_sha256':digest(source),
            'dependencies':dependencies,'classical_V':str(V),'classical_E':str(E),
            'residual':[str(result[j]) for j in range(7)],'zero':not result,
            'generic_quantum_identity_proved':False,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,record);print('SAVED',immutable_export('six_three_direct_classical_check',dict(record,task=task)),flush=True)
    print('CLASSICAL EMPTY RESIDUAL',record['residual'],flush=True)
    return record

if __name__=='__main__':run()
