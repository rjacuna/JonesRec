"""Reconstruct geometric U at one finite-field skein parameter.

All seven insertions share the diagonal-core moments. Full triangular
coordinate interpolation uses the certified cut bound, followed by the
independent quantum slide rows. This produces data for H-guided rational
Newton-system unboiling; a single parameter is never a generic proof.
"""
import argparse
import hashlib
import time
from fractions import Fraction
from pathlib import Path

from sage.all import GF,PolynomialRing,matrix
from six_three_modular_moments import run as moments
from punctured_fusion import compile_morse
from le_geometry import peripheral
from six_three_fused_slide import cut_bound,reconstruct
from fusion_tangle import annular_basis_matrix
from six_three_trace_inputs import RUN
from six_three_unboil import read_operator
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run(prime=1000003,parameter=2,max_states=1000000,slides_path=None):
    import json
    if slides_path is None:raise ValueError("independent full slide certificate required")
    slide_certificate=json.loads(Path(slides_path).read_text())
    if (slide_certificate["prime"],slide_certificate["parameter"])!=(prime,parameter):raise ValueError("slide parameter mismatch")
    started=time.time();store=Store(DEFAULT_DB);field=GF(prime);A=field(parameter)
    curve=peripheral(13,5,0)[0]
    diagram=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
    cuts=cut_bound(curve);base=sum(cuts)//2;maximum=base+6
    assert base==12
    ux=lambda a:(A**(2*a+2)+A**(-2*a-2))**2
    yy=lambda b:-(A**(4*b+2)+A**(-4*b-2))
    if len({ux(a) for a in range(maximum+1)})!=maximum+1 or len({yy(b) for b in range(maximum+1)})!=maximum+1:
        raise ValueError('coordinate interpolation nodes collide')
    design={'schema':'six-three-modular-complete-geometric-trace-v1','prime':prime,'parameter':parameter,
            'slide_certificate_sha256':digest(slide_certificate),'cut_bound':cuts,'base_total_degree':base,'maximum_total_degree':maximum,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('six_three_modular_complete_trace.py','six_three_modular_moments.py','six_three_fused_slide.py')},
            'diagram_sha256':digest(diagram)}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED trace',task,flush=True);return old
    print('TRACE TASK',task,'grid nodes',(maximum+1)*(maximum+2)//2,flush=True)
    values={};dependencies={}
    for a in range(maximum+1):
        for b in range(a+1):
            node=moments(a,b,prime,parameter,max_states,diagram)
            values[a,b]=list(map(field,node['colored_pairings']))
            dependencies[f'{a}:{b}']={'task':node['task'],'sha256':digest(node)}
        store.put(task,'milestone',a,{'completed_nodes':len(values),'all_points_through_a':a})
        print('MILESTONE',a,'nodes',len(values),'seconds',round(time.time()-started,2),flush=True)
    colored=[]
    for j in range(7):
        bound=base+j
        p=reconstruct({(a,b):row[j] for (a,b),row in values.items() if a<=bound},bound)
        for (a,b),row in values.items():
            if p(y=yy(b))(u=ux(a))!=row[j]:raise ValueError('extra geometric coordinate check failed')
        colored.append(p)
    Y=colored[0].parent();X=Y.base_ring();u=X.gen();y=Y.gen()
    change=annular_basis_matrix(7,field).inverse()
    ordinary=[sum(colored[i]*change[i,j] for i in range(7)) for j in range(7)]
    slide_dependencies={'certificate_sha256':digest(slide_certificate),'task':slide_certificate['task']}
    rows={7+j:Y(slide_certificate['rows'][f'right:{j}'])-Y(slide_certificate['rows'][f'left:{j}']) for j in range(12)}
    for degree,p in rows.items():
        if p.degree()!=degree or p[degree].degree()!=0:raise ValueError('slide pivot is not a scalar unit')
        rows[degree]=p/p[degree][0]
    reduced=[]
    for p in ordinary:
        while p.degree()>=7:
            n=p.degree()
            if n not in rows:raise ValueError('missing independently computed slide degree')
            p-=p[n]*rows[n]
        reduced.append(p*(-A**3)**9)
    Z=PolynomialRing(field,'z');z=Z.gen()
    U=matrix(Z,7,7,lambda i,j:Z(reduced[j][i](u=z+2)))
    H=read_operator('C');q=A**-4
    result={'design':design,'task':task,'U':[[str(c) for c in r] for r in U.rows()],
            'H_revision':H['revision'],'H_sha256':digest(H),
            'H_coefficients':[[int(i),int(j),int(field(c)*q**e)] for i,j,e,c in H['coefficients']],
            'q':int(q),'v':int(A**-2),'moment_dependencies':dependencies,'slide_dependencies':slide_dependencies,
            'all_coordinate_identities_checked':True,'generic_quantum_peripheral_membership_proved':False,
            'actual_C_annihilation_proved':False,'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_modular_complete_trace',result),flush=True)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime',type=int,default=1000003);parser.add_argument('--parameter',type=int,default=2)
    parser.add_argument('--max-states',type=int,default=1000000)
    parser.add_argument('--slides-path',required=True)
    args=parser.parse_args();run(**vars(args))
