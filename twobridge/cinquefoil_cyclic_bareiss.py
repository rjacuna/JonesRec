"""Reuse saved exact H orbits; solve their dependence by polynomial Bareiss."""
import argparse,hashlib,json,sys
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector,lcm
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,ROOT
from figure_eight_pipeline import immutable_export


def run(parent,path,order=15):
    store=Store(DEFAULT_DB);source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    original=store.get(parent,'input',0);trace=json.loads(Path(path).read_text())
    assert original['prime'] is None and digest(trace)==original['input_sha256']
    design=dict(original,solver='polynomial Bareiss on saved exact orbits',parent=parent,
                solver_source_sha256=source,order=order)
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:return old
    B=PolynomialRing(QQ,names=('t','s'));K=B.fraction_field();t,s=map(K,B.gens());q=t**-4
    saved=[store.get(parent,'orbit',j) for j in range(order+1)]
    if any(row is None for row in saved):raise ValueError('required exact orbit is not complete')
    rows=[vector(K,rec['row']) for rec in saved];scales=list(map(K,[rec['scale'] for rec in saved]))
    A=matrix(K,rows).transpose()
    sys.path.insert(0,str(ROOT/'aj'));from multitelescoping import fraction_free_kernel
    print('BAREISS',task,A.dimensions(),flush=True)
    kernel=fraction_free_kernel(A)
    dep=next((row for row in kernel if row[-1]),None)
    if dep is None:raise ValueError('no dependence of prescribed order')
    R=[c/g for c,g in zip(dep,scales)]
    common=lcm([c.denominator() for c in R]);R=[K(common*c) for c in R]
    assert sum((c*g*row for c,g,row in zip(R,scales,rows)),vector(K,A.nrows()))==0
    H=list(map(K,trace['operator_coefficients']));P=[K(0)]*(len(R)+len(H)-1)
    for i,c in enumerate(R):
        for j,b in enumerate(H):P[i+j]+=c*K(b)(s=q**i*s)
    result={'task':task,'design':design,'input_trace':trace,'stored_H':trace['design']['stored_H'],
            'left_multiplier':list(map(str,R)),'left_multiplier_order':len(R)-1,
            'operator':list(map(str,P)),'operator_order':len(P)-1,
            'transition':store.get(parent,'transition',0),'exact_Ore_product_R_H':True,
            'exact_normalized_H_orbit_dependence':True,'R_H_empty_zero_inverse_Habiro':True,
            'symbolic_t':True,'symbolic_s':True,'lean_certified':False}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('cinquefoil_H_cyclic_bareiss',result),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('parent');p.add_argument('path');p.add_argument('--order',type=int,default=15)
    a=p.parse_args();run(a.parent,a.path,a.order)
