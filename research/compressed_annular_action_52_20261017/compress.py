"""Exact co-reachable annular action built from the saved outside tangle."""
from pathlib import Path
import sys,json
OLD=Path(__file__).resolve().parents[1]/'symbolic_annular_action_52_20261017'
sys.path[:0]=[str(OLD),str(OLD.parents[1]/'twobridge')]
import action as A


def decode(rows):
    return {tuple(tuple(e) for e in key):{tuple(row[:4]):row[4] for row in poly} for key,poly in rows}


def read(name):return decode(json.loads((OLD/'measured'/name).read_text())['values'])


class ObservableAction:
    def __init__(self,kernel,count):self.kernel=kernel;self.count=count;self.images={};self.compositions=0
    def image(self,state):
        if state not in self.images:
            m=self.count;out={}
            for key,p in self.kernel.items():
                target,factor=A.glue(state,key,[-4*(k+1) for k in range(m)],[-4*(m+k+1) for k in range(m)],
                    {(1,-4*(k+1)):-4*(k+1) for k in range(m)})
                A.accumulate(out.setdefault(target,{}),A.product(p,factor));self.compositions+=1
            self.images[state]=A.clean(out)
        return self.images[state]
    def apply(self,values):
        out={}
        for key,p in values.items():
            for target,c in self.image(key).items():A.accumulate(out.setdefault(target,{}),A.product(p,c))
        return A.clean(out)


def scale_vector(values,factor):return {k:A.product(p,factor) for k,p in values.items()}

def relation():
    """Five-channel meridian polynomial from the previously proved cut rule."""
    one={(0,0,0,0):1};y={(0,0,0,1):1}
    chi=[{(0,0,0,1):-1},one]
    for r in (1,2):
        factor=[{(0,0,0,2):1,(8*r,0,0,0):1,(0,0,0,0):-2,(-8*r,0,0,0):1},
                {(4*r,0,0,1):-1,(-4*r,0,0,1):-1},one]
        new=[{} for _ in range(len(chi)+2)]
        for i,p in enumerate(chi):
            for j,q in enumerate(factor):A.accumulate(new[i+j],A.product(p,q))
        chi=[{m:c for m,c in p.items() if c} for p in new]
    return chi


def encode(values):return [[list(key),[[*m,c] for m,c in sorted(p.items())]] for key,p in sorted(values.items())]


def specialize(poly,a=2,x=3,y=5):
    from fractions import Fraction
    return sum(c*Fraction(a)**e*Fraction(x)**(b+bp)*Fraction(y)**d for (e,b,bp,d),c in poly.items())


def rank_certificate(basis):
    """A nonzero rational 5x5 minor proves generic independence."""
    keys=sorted(set().union(*(set(v) for v in basis)))
    echelon={};chosen=[];minor=[]
    for key in keys:
        row=[specialize(v.get(key,{})) for v in basis];original=row[:]
        for i,p in sorted(echelon.items()):
            if row[i]:
                c=row[i];row=[a-c*b for a,b in zip(row,p)]
        index=next((i for i,c in enumerate(row) if c),None)
        if index is not None:
            c=row[index];echelon[index]=[v/c for v in row];chosen.append(key);minor.append(original)
            if len(chosen)==len(basis):break
    if len(chosen)!=len(basis):raise ValueError('observable rank below proposed basis; reduce further')
    return {'rank':len(chosen),'specialization':{'A':2,'x':3,'y':5},'selected_states':[list(k) for k in chosen],
        'minor':[[str(v) for v in row] for row in minor]}


def compile_observables():
    import time
    started=time.perf_counter();T=ObservableAction(read('U_annulus.json'),8);v=read('U_outer.json');basis=[v]
    for _ in range(5):v=T.apply(v);basis.append(v)
    chi=relation();residual={}
    for row,c in zip(basis,chi):
        for k,p in row.items():A.accumulate(residual.setdefault(k,{}),A.product(p,c))
    residual=A.clean(residual)
    if residual:raise ValueError('observable relation fails on open boundary states')
    proof=rank_certificate(basis[:5])
    # No coefficient recognition. This is a literal polynomial vector identity.
    return basis[:5],chi,{'seconds':time.perf_counter()-started,'basis_rank':5,'raw_observable_support':len(set().union(*(set(v) for v in basis))),
        'source_action_states':346,'annular_compositions':T.compositions,'relation_residual_states':len(residual),
        'invariant_subspace_verified':True,'independence_certificate':proof}


def arc_arrays(key,count=8):
    mate=[None]*count;wind=[None]*count
    for a,b,u,v in key:
        i=-a//4-1;j=-b//4-1
        mate[i]=j;mate[j]=i;wind[i]=(u,v);wind[j]=(-u,-v)
    if any(v is None for v in mate):raise ValueError('incomplete boundary matching')
    return tuple(mate),tuple(wind)


def loop_signature(left,right):
    """Pair two matchings without allocating a dictionary graph per gluing."""
    lm,lw=left;rm,rw=right;seen=0;counts=[0,0,0]
    for start in range(len(lm)):
        if seen&(1<<start):continue
        cur=start;u=v=0
        while True:
            nxt=lm[cur];du,dv=lw[cur];u+=du;v+=dv;seen|=(1<<cur)|(1<<nxt)
            cur=rm[nxt];du,dv=rw[nxt];u+=du;v+=dv
            if cur==start:break
        u,v=abs(u),abs(v)
        if u>1 or v>1:raise ValueError('non-simple winding after gluing')
        counts[0 if (u,v)==(0,0) else 2 if (u,v)==(1,1) else 1]+=1
    return tuple(counts)


def projection(basis,inners):
    """One Gram matrix shared by U and V, then the five observable coordinates."""
    from math import comb
    outer_keys=sorted(set().union(*(set(v) for v in basis)))
    inner_keys=sorted(set().union(*(set(v) for v in inners.values())))
    arrays={k:arc_arrays(k) for k in set(outer_keys+inner_keys)}
    gram=[[loop_signature(arrays[o],arrays[i]) for i in inner_keys] for o in outer_keys]
    # Gram coefficients are delta^n*x^a*y^b; group common loop factors first.
    outputs={}
    for side,inner in inners.items():
        weights={}
        for o,signatures in zip(outer_keys,gram):
            groups={}
            for i,sig in zip(inner_keys,signatures):
                if i in inner:A.accumulate(groups.setdefault(sig,{}),inner[i])
            value={}
            for (n,a,b),p in groups.items():
                delta={(2*n-4*k,a,0,b):(-1)**n*comb(n,k) for k in range(n+1)}
                A.accumulate(value,A.product(p,delta))
            weights[o]={m:c for m,c in value.items() if c}
        coords=[]
        for row in basis:
            val={}
            for key,p in row.items():A.accumulate(val,A.product(p,weights[key]))
            coords.append({m:c for m,c in val.items() if c})
        outputs[side]=coords
    return outputs,{'gram_rows':len(outer_keys),'gram_columns':len(inner_keys),'gram_pairs':len(outer_keys)*len(inner_keys)}


def advance(state,chi):
    last={}
    for v,c in zip(state,chi[:-1]):
        A.accumulate(last,{m:-n for m,n in A.product(v,c).items()})
    return state[1:]+[{m:c for m,c in last.items() if c}]


def reachable_rank(state,chi):
    from fractions import Fraction
    values=[specialize(p) for p in state];coeff=[specialize(p) for p in chi]
    for j in range(4):values.append(-sum(coeff[k]*values[j+k] for k in range(5)))
    hankel=[[values[i+j] for j in range(5)] for i in range(5)]
    det=Fraction(1)
    for j in range(5):
        pivot=next((i for i in range(j,5) if hankel[i][j]),None)
        if pivot is None:return 0,'0'
        if pivot!=j:hankel[j],hankel[pivot]=hankel[pivot],hankel[j];det=-det
        p=hankel[j][j];det*=p
        for i in range(j+1,5):
            c=hankel[i][j]/p
            for k in range(j+1,5):hankel[i][k]-=c*hankel[j][k]
    return 5,str(det)
