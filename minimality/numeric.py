"""Certified numeric-q exclusions using the version-bound Ore factor patch.

A successful fiber minimality proof transfers to QQ(q,Q). Fiber factors never
constitute generic reductions. E is shift; Q is the sequence index q-power.
"""
import hashlib
from pathlib import Path
from sage.all import QQ,ZZ,PolynomialRing,lcm
from aj import ore_patch
from aj.ore_arithmetic import scaled_polynomial_shift,polynomial_zero_sum
from .algebra import F,q,Q,ordinary,classical,encode
from .storage import manifest,digest

B=PolynomialRing(QQ,'Q');K=B.fraction_field()


def wire(a):
    a=K(a)
    return [[[int(i),int(v.numerator()),int(v.denominator())] for i,v in sorted(p.dict().items())]
            for p in (a.numerator(),a.denominator())]


def specialize(P,g):
    """Gauss normalization at q-g with both endpoints surviving."""
    def valuation(p):
        p=F(p).numerator();n=0
        while p(g,Q)==0:p=p.parent()(p/(q-g));n+=1
        return n
    vals=[valuation(c.numerator())-valuation(c.denominator()) if c else None for c in P]
    minimum=min(v for v in vals if v is not None)
    hypothesis={'g':int(g),'valuation':int(minimum),'coefficient_valuations':vals,
                'horizontal':vals[0]==minimum==vals[-1]}
    if not hypothesis['horizontal']:return hypothesis,None
    out=[]
    for c in P:
        c=c/F(q-g)**minimum
        denominator=B(c.denominator()(g,B.gen()))
        if not denominator:raise ValueError('pole after Gauss normalization')
        out.append(K(B(c.numerator()(g,B.gen())))/denominator)
    return hypothesis,out


class Arithmetic:
    def __init__(self,g):self.g=QQ(g)
    def sigma(self,a,n=1):return scaled_polynomial_shift(K(a),self.g,n)
    def trim(self,P):
        P=list(map(K,P))
        while P and not P[-1]:P.pop()
        return P
    def divide(self,P,G):
        P=self.trim(P);G=self.trim(G)
        if not G:raise ValueError('zero divisor')
        T=[K(0)]*max(0,len(P)-len(G)+1)
        while len(P)>=len(G):
            d=len(P)-len(G);c=P[-1]/self.sigma(G[-1],d);T[d]+=c
            for j,b in enumerate(G):P[d+j]-=c*self.sigma(b,d)
            P=self.trim(P)
        return self.trim(T),P
    def verify(self,P,T,G,rem=()):
        for n in range(max(len(P),len(T)+len(G)-1,len(rem))):
            terms=[a*self.sigma(G[n-i],i) for i,a in enumerate(T) if 0<=n-i<len(G)]
            if n<len(rem):terms.append(rem[n])
            if n<len(P):terms.append(-P[n])
            if not polynomial_zero_sum(terms):return False
        return True
    def adjoint(self,P):return [self.sigma(P[-1-j],j) for j in range(len(P))]
    def cofactor(self,P,a):
        if self.divide(self.adjoint(P),[-a,1])[1]:raise ValueError('invalid adjoint factor')
        X=[K(1),-a];G=[K(0)]*(len(P)-1)
        for j in range(len(G)-1,-1,-1):
            G[j]=self.sigma((P[j+1]-(G[j+1] if j+1<len(G) else 0))/X[1],-1)
        if not self.verify(P,X,G):raise ValueError('adjoint product check failed')
        return G
    def regular(self,a,start=0):
        a=K(a)
        if not a:raise ValueError('zero regularity guard')
        last=start-1;g=int(self.g)
        for p in (a.numerator(),a.denominator()):
            for root,_ in p.roots(QQ):
                if root<1 or root.denominator()!=1:continue
                value=int(root);n=0
                while value%g==0:value//=g;n+=1
                if value==1 and n>=start:last=max(last,n)
        return last+1


class Sequence:
    def __init__(self,P,values,arithmetic,start):
        self.P=P;self.values=dict(values);self.A=arithmetic;self.start=start
    def at(self,a,n):
        a=K(a);den=a.denominator()(self.A.g**n)
        if not den:raise ValueError('coefficient pole')
        return QQ(a.numerator()(self.A.g**n))/den
    def value(self,n):
        if n in self.values:return self.values[n]
        r=len(self.P)-1
        for j in range(self.start,n+1):
            if j in self.values:continue
            k=j-r
            if k<self.start or any(k+i not in self.values for i in range(r)):
                raise ValueError('missing independent numeric anchor')
            co=[self.at(a,k) for a in self.P]
            if not co[-1]:raise ValueError('leading zero needs an independent anchor')
            self.values[j]=-sum(co[i]*self.values[k+i] for i in range(r))/co[-1]
        return self.values[n]
    def residual(self,G,n):return sum(self.at(a,n)*self.value(n+i) for i,a in enumerate(G))
    def test(self,G):
        T,rem=self.A.divide(self.P,G)
        if rem or not self.A.verify(self.P,T,G):raise ValueError('invalid factor identity')
        n=max(self.start,*[self.A.regular(a,self.start) for a in T+G if a])
        values=[self.residual(G,n+j) for j in range(len(T)-1)]
        return {'annihilates_germ':not any(values),'window_start':n,'window_length':len(values),
                'residuals':list(map(str,values)),'quotient':list(map(wire,T)),'factor':list(map(wire,G))}
    def nonzero(self):
        n=max(self.start,*[self.A.regular(a,self.start) for a in self.P if a])
        for j in range(n,n+len(self.P)-1):
            if self.value(j):return {'index':j,'value':str(self.value(j))}
        raise ValueError('numeric nonzero germ not established')


def run(P,anchors,annihilation,binding,g=2,progress=None):
    if not (annihilation.get('verified') or annihilation.get('assumed')):raise ValueError('annihilation replay or explicit hypothesis required')
    g=ore_patch.check_q(g);ore_patch.install()
    from ore_algebra import OreAlgebra
    from ore_algebra.ore_operator_1_1 import UnivariateOreOperatorOverUnivariateRing
    import inspect
    from sage.env import SAGE_VERSION
    backend={'name':'patched-ore-algebra-0.5','g':int(g),'sage':SAGE_VERSION,
        'patch_sha256':hashlib.sha256(Path(ore_patch.__file__).read_bytes()).hexdigest(),
        'factor_source_sha256':hashlib.sha256(Path(inspect.getfile(UnivariateOreOperatorOverUnivariateRing)).read_bytes()).hexdigest()}
    sources=manifest();P,v=ordinary(P);hypothesis,specialized=specialize(P,g)
    result={'schema':'minimality-numeric-v1','source':sources,'backend':backend,'binding':binding,
        'annihilation':annihilation,'specialization':hypothesis,'status':'open','jobs':[],'orders':{}}
    if specialized is None:return result
    start=annihilation.get('valid_from',0)+v;A=Arithmetic(g)
    values={n:QQ(c.numerator()(g))/QQ(c.denominator()(g)) for n,c in anchors.items()}
    result['anchors']=[[int(n),str(c)] for n,c in sorted(values.items())]
    seq=Sequence(specialized,values,A,start);result['nonzero']=seq.nonzero()
    result['classical']=classical(P)
    admissible=result['classical']['admissible_orders'];r=len(P)-1
    result['admissible_orders']=admissible
    OA=OreAlgebra(B,('E',{B.gen():g*B.gen()},{}))
    def ore(G):
        common=lcm([c.denominator() for c in G]);return OA([B(c*common) for c in G])
    def search(G,early=False):
        op=ore(G);families=op.right_factors(order=1,early_termination=early)
        for family in families:
            for f in family:
                if op.quo_rem(f)[1]:raise ValueError('backend returned a nonfactor')
        job={'orientation':'direct' if G==specialized else 'adjoint',
             'complete':not early,'families':[[[wire(K(f[i])) for i in range(f.order()+1)] for f in family] for family in families],
             'checks':[]}
        result['jobs'].append(job);return families,job
    if progress:progress({'stage':'numeric-specialization','g':int(g),'order':r,'admissible_orders':admissible})
    if not admissible:result['status']='minimal'
    else:
        direct,job=search(specialized)
        for family in direct:
            L=family[0].lclm(*family[1:]);job['checks'].append(seq.test([K(L[i]) for i in range(L.order()+1)]))
        no_one=not direct
        result['orders']['1']={'excluded':all(not c['annihilates_germ'] for c in job['checks']),
                                'no_first_order_right_factor':no_one}
        if r-1 in admissible and r>2:
            dual=A.adjoint(specialized);first,one=search(dual,True)
            if no_one and r==3 and first:
                f=first[0][0];cofactor=A.cofactor(specialized,-K(f[0])/K(f[1]));check=seq.test(cofactor)
                one['checks'].append(check)
                if not check['annihilates_germ']:
                    result['orders'][str(r-1)]={'excluded':True,'route':'nonzero-cofactor-no-first-order-factor'}
            if not result['orders'].get(str(r-1),{}).get('excluded'):
                families,job=search(dual);complete=True
                for family in families:
                    if len(family)!=1:complete=False;job['checks'].append({'status':'open','reason':'adjoint family requires numeric rational-system solver'});continue
                    f=family[0];G=A.cofactor(specialized,-K(f[0])/K(f[1]));check=seq.test(G)
                    job['checks'].append(check)
                    if check['annihilates_germ']:complete=False
                result['orders'][str(r-1)]={'excluded':complete,'route':'adjoint'}
        if all(result['orders'].get(str(k),{}).get('excluded') for k in admissible):result['status']='minimal'
    if manifest()!=sources:raise ValueError('source changed during numeric proof')
    result['minimality_verified']=result['status']=='minimal'
    result['checking_scope']='exact specialization and residual algebra; trusted complete patched ore_algebra; inherited geometric annihilation scope'
    result['transfer']='Nonzero endpoint residues at q=g preserve every generic right-factor order; specialized nonzero sequence minimality excludes all generic proper annihilating right factors.'
    return result
