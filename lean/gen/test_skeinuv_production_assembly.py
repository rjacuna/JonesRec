"""Compare the actual U/V assembly with independent dense quotient coordinates.

The source supplies compute_central, SlideReducer, and execute. The oracle
solves a triangular basis matrix; it never invokes the reduction loop.
"""
import hashlib
import json
import sys
import tempfile
import time
from pathlib import Path
from unittest.mock import patch
from sage.all import matrix, vector

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge')]
import generic as G
import checkpoints as CP
import run as R
from quantum_longitude import K,Y,t,x,y,SlideReducer


def yp(rows):
    return Y(sum(c*K(t)**a*K(x)**(b+bp)*y**d for (a,b,bp,d),c in rows.items()))


def encode(p):
    out=[]
    for d,c in enumerate(Y(p).list()):
        if not c:continue
        denominator=c.denominator().dict()
        assert len(denominator)==1
        (da,db),dc=next(iter(denominator.items()))
        for (a,b),v in c.numerator().dict().items():
            coefficient=v/dc
            assert coefficient.denominator()==1
            total=b-db;left=total//2;right=total-left
            out.append([int(a-da),int(left),int(right),int(d),int(coefficient)])
    return out


def central(rank,side,weight,framing,mirror):
    channel=G.bb+G.bb
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp);R.START=time.monotonic();R.PEAK=0
        R.OUT=path/'results';R.STORE=CP.Store(path/'cp',{})
        R.RESULTS=CP.Results(R.OUT,R.STORE.identity)
        R.STORE.save(side+'-weights',{'weights':{channel:weight},'index':1,'complete':True})
        try:
            with patch.object(R,'emit',lambda **kw:None):
                return R.compute_central(side,{'framing':framing,'mirror_A':mirror,'maximum_power':rank-1})
        finally:R.STORE.close()


def dense_coordinates(rank,raw_relations,p):
    bound=3*rank-3
    basis=[y**i for i in range(rank)]+raw_relations
    B=matrix(K,bound+1,bound+1,lambda i,j:basis[j][i])
    return list((B.inverse()*vector(K,[Y(p)[i] for i in range(bound+1)]))[:rank])


checks=[];asymmetric=0;mirror_witness=0
for rank in (1,2,3,4):
    raw=[];left=[];right=[]
    for j in range(2*rank-2):
        degree=rank+j
        relation=y**degree-(j+1+(t+1/t)*x)*y**(rank-1)+x
        raw.append(relation)
        l=Y((j+1)*x+t*y**(rank-1))
        left.append(l);right.append(l+(j+2)*K(t)**(j-2)*relation)
    channel=G.bb+G.bb
    fy=-G.power(channel+channel+2)-1/G.power(channel+channel+2)
    fx=-G.power(G.aa+G.aa+2)-1/G.power(G.aa+G.aa+2)
    uweight=fx if rank==1 else fx+fy
    vweight=G.F(2) if rank==1 else 1+fx*fy
    upoly=Y(x) if rank==1 else Y(x+y)
    vpoly=Y(2) if rank==1 else Y(1+x*y)
    for mirror_u,mirror_v in ((False,False),(True,False),(False,True),(True,True)):
        for frame in (-2,0,3):
            uf=frame;vf=1-frame;uw=2;vw=-1
            explicit=(frame==3)
            us=-2 if explicit else 0;vs=2 if explicit else 1
            ucols=central(rank,'U',uweight,uf,mirror_u)
            vcols=central(rank,'V',vweight,vf,mirror_v)
            for columns,polynomial,w,mirror in ((ucols,upoly,uf,mirror_u),(vcols,vpoly,vf,mirror_v)):
                for j,column in enumerate(columns):
                    assert yp(column)==(-K(t)**3)**(-w if mirror else w)*polynomial*y**j
            design={'rank':rank,'saved_slides':{'left':[encode(p) for p in left],'right':[encode(p) for p in right]},
                    'designs':{'U':{'surface_writhe':uw},'V':{'surface_writhe':vw}}}
            if explicit:
                design['designs']['U']['slope']=us;design['designs']['V']['slope']=vs
            with tempfile.TemporaryDirectory() as tmp:
                path=Path(tmp);source=path/'design.json';source.write_text(json.dumps(design))
                with patch.object(R,'compute',lambda side,d:ucols if side=='U' else vcols),\
                     patch.object(R,'source_pin',lambda *args:{'sources':{}}),\
                     patch.object(R,'freeze_sources',lambda *args:None),\
                     patch.object(R,'emit',lambda **kw:None):
                    result,receipt=R.execute(source,path/'run',backend='central',workers=1,task_cache=False)
                assert receipt['publication_order']==['U','V']
                for side,polynomial,w,mirror,surface,slope in (
                    ('U',upoly,uf,mirror_u,uw,us),('V',vpoly,vf,mirror_v,vw,vs)):
                    total=(-w if mirror else w)-surface-slope
                    expected=matrix(K,rank,rank,lambda i,j:dense_coordinates(rank,raw,(-K(t)**3)**total*polynomial*y**j)[i])
                    assert result[side]==expected,(rank,side,frame,mirror)
                    if expected!=expected.transpose():asymmetric+=1
                    if mirror and w and rank>1:
                        wrong=matrix(K,rank,rank,lambda i,j:dense_coordinates(rank,raw,(-K(t)**3)**(w-surface-slope)*polynomial*y**j)[i])
                        assert expected!=wrong;mirror_witness+=1
                    saved=json.loads((path/'run/results'/f'{side}_matrix.json').read_text())
                    assert matrix(K,[[K(c) for c in row] for row in saved])==expected
            checks.append({'rank':rank,'mirror_U':mirror_u,'mirror_V':mirror_v,'framing_U':uf,
                           'framing_V':vf,'explicit_slopes':explicit})
assert asymmetric and mirror_witness
rejections=0
for rows in ({2:y**3},{2:x*y**2+1},{2:y**2+1/(t+1)}):
    try:SlideReducer(2,rows)
    except ValueError:rejections+=1
    else:raise AssertionError('invalid slide accepted')
try:SlideReducer(2,{2:y**2+1}).columns([y**3,1])
except ValueError:rejections+=1
else:raise AssertionError('missing independent row accepted')
try:SlideReducer(2,{2:y**2+1}).columns([1])
except ValueError:rejections+=1
else:raise AssertionError('wrong column count accepted')
files=[ROOT/'twobridge/symbolic_fusion_runtime/run.py',ROOT/'twobridge/quantum_longitude.py',
       ROOT/'twobridge/symbolic_fusion_runtime/descent.py',ROOT/'twobridge/symbolic_fusion_runtime/generic.py',Path(__file__).resolve()]
record={'status':'passed','assembly_cases':len(checks),'matrices':2*len(checks),'rejections':rejections,
        'asymmetric_orientation_witnesses':asymmetric,'mirror_order_witnesses':mirror_witness,'cases':checks,
        'oracle':'Independent dense basis solve in the quotient by separately supplied slide rows; source compute_central and execute used unchanged.',
        'source_hashes':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
(ROOT/'lean/validation/skeinuv-production-assembly-sage-2026-10-20.json').write_text(json.dumps(record,indent=2)+'\n')
print('PRODUCTION_ASSEMBLY_PASS',len(checks),'U/V pairs;',2*len(checks),'matrices;',rejections,'rejections')
