"""Reconstruct an entire 6_3 slide polynomial by exact puncture pairings.

The cut bound proves total degree <=D in u=x^2,y. Admissible nodes
(u_a,y_b), 0<=b<=a<=D, give a unisolvent triangular grid over Q(A).
Thus this is coordinate reconstruction, not a Jones-color-prefix test.
Every dual pairing and its fusion frontier is immutable and resumable.
"""
import argparse,hashlib,time
from fractions import Fraction as F
from pathlib import Path
from sage.all import PolynomialRing,ZZ,binomial
from punctured_fusion import compile_morse,evaluate,KL
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from skein2disk import seg_intersection
from polygon_simplify import meets_triangle
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from six_three_trace_inputs import RUN
from figure_eight_pipeline import immutable_export
from le_geometry import peripheral


def cut_bound(p):
    cuts=[((F(1),F(1)),(F(-1),F(1)+F(1,10**9))),
          ((F(5),F(1)),(F(7),F(1)+F(1,10**9)))]
    counts=[sum(seg_intersection(a,b,v[:2],p[(i+1)%len(p)][:2]) is not None
                for i,v in enumerate(p)) for a,b in cuts]
    if sum(counts)%2:raise ValueError('even meridian parity required')
    return counts


def annulus_certificate(p,color):
    inner=basis(1)[0].v;outer=basis(max(1,color))[-1].v
    triangles=[]
    for i in range(4):
        j=(i+1)%4
        a,b,c,d=[(*v,F(1,2)) for v in (inner[i],inner[j],outer[j],outer[i])]
        triangles.extend([(a,b,c),(a,c,d)])
    for triangle in triangles:
        # Color one has a degenerate annulus, with no deformation needed.
        if color<=1:break
        for i,v in enumerate(p):
            if meets_triangle(*triangle,v,p[(i+1)%len(p)]):raise ValueError('basis collar meets attaching curve')
    return {'colored_core_and_parallel_basis_in_disjoint_annulus':True,'color':color}


def reconstruct(values,D):
    """Newton interpolation on the admissible triangular grid."""
    A=KL.A;P=PolynomialRing(KL.R,'u');u=P.gen();Y=PolynomialRing(P,'y');y=Y.gen()
    ux=lambda a:(A**(2*a+2)+A**(-2*a-2))**2
    yy=lambda b:-(A**(4*b+2)+A**(-4*b-2))
    out=Y(0);basis_y=Y(1)
    for b in range(D+1):
        nodes=[]
        for a in range(b,D+1):
            old=out(y=yy(b))(u=ux(a));den=basis_y(y=yy(b))
            nodes.append((ux(a),(values[a,b]-old)/KL.R(den)))
        row=P.lagrange_polynomial(nodes)
        if row.degree()>D-b:raise ValueError('interpolation degree exceeded')
        out+=row*basis_y;basis_y*=y-yy(b)
    for (a,b),value in values.items():
        if out(y=yy(b))(u=ux(a))!=value:raise ValueError('coordinate interpolation mismatch')
    return out


def run(name='right',color=5,max_states=None):
    started=time.time();store=Store(DEFAULT_DB)
    old=store.get(RUN,'reconstruction',f'{name}:{color}')
    if old is not None:
        certificate=store.get(old['task'],'certificate',0)
        if certificate and certificate.get('full_coordinate_reconstruction'):
            print('REUSED certified coordinates',name,color,old['task'],flush=True)
            return certificate
    p=peripheral(13,5,0)[0] if name=='U' else slide(13,5)[0 if name=='left' else 1]
    core=[(*v,F(1,2)) for v in basis(1)[0].v]
    diagram=compile_morse([p,core]);counts=cut_bound(p);D=sum(counts)//2+color
    collar=annulus_certificate(p,color);w=product_jet(p,0)[1](x=-2,y=-2)/6
    if w.denominator()!=1:raise ValueError('nonintegral surface framing')
    w=int(w);A=KL.A
    design={'schema':'six-three-fused-slide-coordinates-v1','side':name,'color':color,
            'diagram':diagram,'cut_intersections':counts,'total_degree_u_y':D,
            'ordinary_framing':w,'collar':collar,
            'sources':{f:hashlib.sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
                       for f in ('six_three_fused_slide.py','punctured_fusion.py','mixed_fusion_tree.py')}}
    task=digest(design);store.put(task,'input',0,design)
    print('TASK',task,'side',name,'color',color,'bound',D,'nodes',(D+1)*(D+2)//2,'events',len(diagram['instructions']),'peak objects',diagram['peak_objects'],flush=True)
    values={}
    for a in range(D+1):
        for b in range(a+1):
            slot=f'{a}:{b}';point=store.get(task,'pairing',slot)
            if point is None:
                pointtask=digest({'parent':task,'punctures':[a,a,2*b]})
                store.put(pointtask,'input',0,{'parent':task,'punctures':[a,a,2*b]})
                value,stats=evaluate(diagram,[1,color],a,a,2*b,store,pointtask,max_states)
                value*=(-A**3)**(w-diagram['writhes'][0])
                value*=((-1)**color*A**(color*(color+2)))**(-diagram['writhes'][1])
                point={'value':str(value),'stats':stats,'task':pointtask}
                store.put(task,'pairing',slot,point)
                print('saved node',slot,'states',stats['peak_fusion_states'],'seconds',round(time.time()-started,2),flush=True)
            values[a,b]=KL.R(point['value'])
        store.put(task,'milestone',a,{'all_puncture_labels_through':a,'completed_nodes':len(values)})
    print('reconstructing coordinates',flush=True);polynomial=reconstruct(values,D)
    # Expand coefficients only after closing the colored graph. Genuine
    # handlebody skeins have integer Laurent coefficients, so projector
    # denominators must cancel completely.
    raw=[]
    for j,row in enumerate(polynomial):
        for i,co in enumerate(row):
            if not co:continue
            den=co.denominator()
            if len(den.dict())!=1:raise ValueError('uncancelled projector/interpolation denominator')
            exponent,constant=next(iter(den.dict().items()))
            for e,v in co.numerator().dict().items():
                v=ZZ(v/constant)
                if v:raw.append([int(e-exponent),2*i,j,int(v)])
    raw.sort();store.put(task,'colored_result',0,raw)
    # S_n(y)=sum_k (-1)^k binom(n-k,k)y^(n-2k). Lower
    # ordinary insertions therefore recover the requested monomial row.
    ordinary=None;dependencies={}
    if color>0:
        terms={tuple(row[:3]):row[3] for row in raw}
        for k in range(1,color//2+1):
            j=color-2*k;mult=int(-(-1)**k*binomial(color-k,k))
            ref=store.get(RUN,'reconstruction',f'{name}:{j}')
            source=store.get(ref['task'],'result',0);dependencies[str(j)]={'task':ref['task'],'sha256':digest(source)}
            for e,i,k,c in source:terms[e,i,k]=terms.get((e,i,k),0)+mult*c
        ordinary=[[*m,c] for m,c in sorted(terms.items()) if c]
        store.put(task,'result',0,ordinary)
        previous=store.get(RUN,'reconstruction',f'{name}:{color}')
        if previous is not None:
            if store.get(previous['task'],'result',0)!=ordinary:raise ValueError('independent ordinary row disagrees')
            store.put(task,'independent_check',0,{'exact_whole_polynomial_equality':True,'reference':previous})
        else:store.put(RUN,'reconstruction',f'{name}:{color}',{'task':task})
    receipt={'design':design,'task':task,'colored_terms':len(raw),'ordinary_terms':None if ordinary is None else len(ordinary),
             'lower_ordinary_dependencies':dependencies,'full_coordinate_reconstruction':True,
             'actual_C_annihilation_proved':False,'peripheral_PChat_computed':False}
    store.put(task,'certificate',0,receipt)
    print('SAVED',immutable_export('six_three_fused_slide',receipt),flush=True)
    return receipt


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--side',choices=['left','right','U'],default='right')
    parser.add_argument('--color',type=int,default=5);parser.add_argument('--max-states',type=int,default=None)
    args=parser.parse_args();run(args.side,args.color,args.max_states)
