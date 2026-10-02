"""Compile a braid or standard plat into a color-symbolic recoupling sum.

No knot-specific formula or fitted recurrence is an input. The output uses
finite sums, admissibility guards, quantum factorials and monomials in A.
It is a source expression for holonomic elimination, NOT a recurrence proof.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import prod

@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple
    def __add__(self,b): return node('add',self,b)
    def __radd__(self,b): return node('add',b,self)
    def __sub__(self,b): return node('sub',self,b)
    def __rsub__(self,b): return node('sub',b,self)
    def __mul__(self,b): return node('mul',self,b)
    def __rmul__(self,b): return node('mul',b,self)
    def __truediv__(self,b): return node('div',self,b)
    def __floordiv__(self,b): return node('floor',self,b)
    def __neg__(self): return node('sub',0,self)


def expr(x):
    return x if isinstance(x,Expr) else Expr('int',(int(x),))


def node(op,*args):
    args=tuple(map(expr,args))
    if op=='mul':
        if expr(0) in args: return expr(0)
        if args[0]==expr(1): return args[1]
        if args[1]==expr(1): return args[0]
    if op=='add':
        if args[0]==expr(0): return args[1]
        if args[1]==expr(0): return args[0]
    return Expr(op,args)


def var(name): return Expr('var',(name,))
def times(xs): return prod(xs,start=expr(1))
def delta(n): return node('sign',n)*node('qint',n+1)
def qfac(n): return node('qfac',n)
def adm(a,b,c): return node('adm',a,b,c)
def guard(condition,body): return node('guard',condition,body)
def eq(a,b): return node('eq',a,b)
def both(*xs): return node('and',*xs)
def le(a,b): return node('le',a,b)


def index_key(e):
    """An exact affine normal form, treating floors as opaque atoms.

    This recognizes equal integer index expressions without moving a floor
    through an addition or assuming a parity class.
    """
    def linear(e):
        op,a=e.op,e.args
        if op=='int': return {('constant',):a[0]}
        if op in ('add','sub'):
            out=linear(a[0]);sign=1 if op=='add' else -1
            for k,c in linear(a[1]).items(): out[k]=out.get(k,0)+sign*c
            return out
        if op=='mul':
            if a[0].op=='int': return {k:a[0].args[0]*c for k,c in linear(a[1]).items()}
            if a[1].op=='int': return {k:a[1].args[0]*c for k,c in linear(a[0]).items()}
        atom=(op,tuple(index_key(x) if isinstance(x,Expr) else x for x in a))
        return {atom:1}
    return tuple(sorted(((k,c) for k,c in linear(e).items() if c),key=repr))


def theta(a,b,c):
    u,v,w=(a+b-c)//2,(b+c-a)//2,(a+c-b)//2
    return node('sign',u+v+w)*times(map(qfac,[u+v+w+1,u,v,w])) / times(map(qfac,[u+v,v+w,u+w]))


class Compiler:
    def __init__(self): self.counter=0
    def fresh(self,prefix):
        name=f'{prefix}{self.counter}';self.counter+=1
        return var(name)
    def summation(self,v,lo,hi,step,body):
        return Expr('sum',(v.args[0],expr(lo),expr(hi),expr(step),body))
    def tet(self,a,b,e,c,d,f):
        aa=[(a+d+e)//2,(b+c+e)//2,(a+b+f)//2,(c+d+f)//2]
        bb=[(b+d+e+f)//2,(a+c+e+f)//2,(a+b+c+d)//2]
        common=next((u for u in aa if any(index_key(u)==index_key(v) for v in bb)),None)
        singleton=getattr(self,'simplify_support',False) and common is not None
        z=common if singleton else self.fresh('z')
        summand=node('sign',z)*qfac(z+1)/times([qfac(z-u) for u in aa]+[qfac(v-z) for v in bb])
        total=(guard(both(*(le(u,z) for u in aa),*(le(z,v) for v in bb)),summand)
               if singleton else self.summation(z,node('max',*aa),node('min',*bb)+1,1,summand))
        return (times(qfac(v-u) for v in bb for u in aa)/times(map(qfac,[a,b,c,d,e,f])) *
            total)
    def recouple(self,a,b,i,c,d,j):
        support=both(adm(a,b,i),adm(c,d,i),adm(a,d,j),adm(b,c,j))
        if (getattr(self,'simplify_support',False) and j==expr(0)
                and index_key(a)==index_key(b)==index_key(c)==index_key(d)):
            # Engine.TerminalChannel.recouple_terminal proves this scalar
            # identity for every admissible channel and formal A. Retain
            # all original guards, including parity and triangle bounds.
            return guard(support,theta(a,b,i)/(delta(a)*delta(a)))
        return guard(support,
            self.tet(a,d,i,c,b,j)*delta(j)/(theta(a,d,j)*theta(b,c,j)))
    def twist(self,a,b,c,sign,power_count=1):
        power=(c*(c+2)-a*(a+2)-b*(b+2))//2
        return node('sign',power_count*((a+b-c)//2))*node('Apow',sign*power_count*power)
    def compile(self,word,strands,closure='plat',writhe=None,collapse_runs=False,simplify_support=False):
        """Optionally fuse equal signed letters using the recoupling inverse law.

        A run has one pair of recouplings and a powered twist, as in the
        formal SigmaPower.sigma_pow theorem. No guessed recurrence is used.
        simplify_support pins tetrahedron sums with a common lower/upper
        index and removes the terminal channel, retaining membership guards.
        Python-to-Lean source identification remains a separate obligation.
        """
        word=list(map(int,word));m=int(strands);n=var('n')
        self.simplify_support=bool(simplify_support)
        if m<2 or any(not 1<=abs(l)<m for l in word):
            raise ValueError('invalid braid word or strand count')
        if closure not in ('plat','markov') or closure=='plat' and m%2:
            raise ValueError('standard plats require even strand count')
        if closure=='plat' and writhe is None:
            writhe=plat_writhe(word,m)
        if closure=='markov': writhe=sum(1 if l>0 else -1 for l in word)
        def walk(pos,state,start):
            if pos==len(word):
                return guard(both(*(eq(a,b) for a,b in zip(state,start))),expr(1))
            letter=word[pos];k=abs(letter);sign=1 if letter>0 else -1
            end=pos+1
            if collapse_runs:
                while end<len(word) and word[end]==letter: end+=1
            count=end-pos
            if k==1:
                return self.twist(n,n,state[0],sign,count)*walk(end,state,start)
            x=n if k==2 else state[k-3]
            y=state[k-1];old=state[k-2]
            terminal=self.simplify_support and end==len(word)
            new=start[k-2] if terminal else self.fresh('c')
            ns=list(state);ns[k-2]=new
            if (terminal and sign==1 and count==1 and new==expr(0)
                    and index_key(x)==index_key(n)==index_key(y)):
                # Engine.TerminalSum.terminal_sum derives this from the
                # projected cup slide. Keep the old and new channel guards.
                support=both(adm(x,n,old),adm(old,n,y),adm(x,n,new),adm(new,n,y))
                coefficient=self.recouple(x,n,old,n,y,new)/self.twist(n,n,old,1)
                return guard(support,coefficient*walk(end,ns,start))
            e=self.fresh('e')
            coefficient=self.recouple(x,n,old,n,y,e)*self.twist(n,n,e,sign,count)*self.recouple(n,n,e,y,x,new)
            block=self.summation(e,0,2*n+1,2,guard(adm(x,e,y),coefficient))
            if terminal:
                return guard(both(adm(x,n,new),adm(new,n,y)),block*walk(end,ns,start))
            return self.summation(new,node('abs',x-n),x+n+1,2,
                guard(adm(new,n,y),block*walk(end,ns,start)))
        if closure=='plat':
            state=[expr(0) if i%2==0 else n for i in range(m-1)]
            bracket=walk(0,state,state)*times(delta(n) for _ in range(m//2))
        else:
            def trees(state):
                if len(state)==m-1:
                    return delta(state[-1])*walk(0,state,state)
                prev=state[-1] if state else n
                c=self.fresh('s')
                return self.summation(c,node('abs',prev-n),prev+n+1,2,trees(state+[c]))
            bracket=trees([])
        prefactor=node('sign',n*(writhe+1))*node('Apow',-writhe*n*(n+2))/node('qint',n+1)
        return prefactor*bracket


def plat_writhe(word,m):
    """Orient the standard plat by following its component; reject links."""
    def step(p,l):
        k=abs(l)
        return k+1 if p==k else k if p==k+1 else p
    L=len(word);orient={};seen=set();level,p,d=0,1,1
    while (level,p,d) not in seen:
        seen.add((level,p,d));orient[level,p]=d
        if d==1:
            if level==L: p=p+1 if p%2 else p-1;d=-1
            else: p=step(p,word[level]);level+=1
        else:
            if level==0: p=p+1 if p%2 else p-1;d=1
            else: level-=1;p=step(p,word[level])
    if len(orient)!=m*(L+1): raise ValueError('plat has more than one component')
    return sum((1 if l>0 else -1)*orient[i,abs(l)]*orient[i,abs(l)+1] for i,l in enumerate(word))


def evaluate(root,n,A):
    """Evaluate the generated expression, without calling the braid engine."""
    @lru_cache(None)
    def qint(k): return (A**(2*k)-A**(-2*k))/(A**2-A**(-2))
    @lru_cache(None)
    def fact(k):
        if k<0: raise ValueError('negative factorial on active support')
        return prod((qint(j) for j in range(1,k+1)),start=A**0)
    def go(e,env):
        op,a=e.op,e.args
        if op=='int': return a[0]
        if op=='var': return env[a[0]]
        if op=='sum':
            name,lo,hi,step,body=a
            out=A*0
            for k in range(int(go(lo,env)),int(go(hi,env)),int(go(step,env))):
                out+=go(body,dict(env,**{name:k}))
            return out
        if op=='guard': return go(a[1],env) if go(a[0],env) else A*0
        if op=='and': return all(go(x,env) for x in a)
        if op=='mul':
            left=go(a[0],env)
            return left*go(a[1],env) if left else 0
        v=[go(x,env) for x in a]
        if op=='add': return v[0]+v[1]
        if op=='sub': return v[0]-v[1]
        if op=='div': return v[0]/v[1]
        if op=='floor': return v[0]//v[1]
        if op=='abs': return abs(v[0])
        if op=='max': return max(v)
        if op=='min': return min(v)
        if op=='eq': return v[0]==v[1]
        if op=='le': return v[0]<=v[1]
        if op=='adm':
            x,y,z=v
            return (x+y+z)%2==0 and abs(x-y)<=z<=x+y
        if op=='sign': return -1 if v[0]%2 else 1
        if op=='Apow': return A**v[0]
        if op=='dPow': return (A**2-A**(-2))**v[0]
        if op=='qint': return qint(v[0])
        if op=='qfac': return fact(v[0])
        raise ValueError(op)
    return go(root,{'n':int(n)})


def serialize(root):
    """DAG encoding keeps repeated index expressions compact."""
    nodes=[];memo={}
    def add(e):
        if e in memo: return memo[e]
        if e.op in ('int','var'): a=list(e.args)
        elif e.op=='sum': a=[e.args[0]]+[add(x) for x in e.args[1:]]
        else: a=[add(x) for x in e.args]
        i=len(nodes);nodes.append({'op':e.op,'args':a});memo[e]=i;return i
    rid=add(root)
    return {'root':rid,'nodes':nodes,'color':'N=n+1','variable':'q=A^(-4)'}


def main():
    import argparse,json
    from pathlib import Path
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--word',required=True,help='comma-separated signed braid generators')
    ap.add_argument('--strands',type=int,required=True)
    ap.add_argument('--closure',choices=['plat','markov'],default='plat')
    ap.add_argument('--collapse-runs',action='store_true')
    ap.add_argument('--simplify-support',action='store_true')
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args();word=[int(x) for x in args.word.split(',')]
    c=Compiler();root=c.compile(word,args.strands,args.closure,
        collapse_runs=args.collapse_runs,simplify_support=args.simplify_support)
    data=serialize(root);data.update(word=word,strands=args.strands,closure=args.closure,
        status='generated_source_expression',recurrence_certified=False,
        collapse_runs=args.collapse_runs,simplify_support=args.simplify_support)
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(data,indent=2)+'\n')
    print(f'{len(data["nodes"])} DAG nodes; {c.counter} bound variables; no fitted recurrence used')

if __name__=='__main__': main()
