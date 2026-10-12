"""Finite-state residual certificates over QQ(t,s), q=t^-4.

The input is a geometric trace matrix U(z), acting on column coordinates.
The inverse-Newton equation uses U_j^T and Z=a(s)+E^-1. Negative-index
vectors are zero. No candidate recurrence is used to compute initial data.
"""
from parallel_backend import ordered_map
from sage.all import QQ, GF, PolynomialRing, matrix, vector, lcm, gcd
from newton_trace_intertwiner import orbit_nonzero


class ForwardTrace:
    def __init__(self, coefficients, initial):
        self.B = PolynomialRing(QQ, names=('t', 's'))
        self.K = self.B.fraction_field()
        self.t, self.s = map(self.K, self.B.gens())
        self.q, self.v = self.t**-4, self.t**-2
        self.base = PolynomialRing(QQ, 't').fraction_field()
        self.bt = self.base.gen()
        Z = PolynomialRing(self.K, 'z')
        self.U = matrix(Z, coefficients)
        self.r = self.U.nrows()
        if self.U.ncols() != self.r or len(initial) != self.r:
            raise ValueError('square trace matrix and matching initial vector required')
        self.initial = vector(self.base, initial)
        self.m = max(0, int(max(c.degree() for c in self.U.list())))
        self.n = self.r*(self.m+1)
        self.a = self.q*self.s + 1/(self.q*self.s)
        self.lam = -(self.v*self.s + 1/(self.v*self.s))
        self.beta = -(self.q*self.s-1/(self.q*self.s))*(self.v*self.q*self.s-1/(self.v*self.q*self.s))
        self.Uj = [matrix(self.K, self.r, self.r,
                         lambda i,j: self.U[j,i][h]) for h in range(self.m+1)]
        powers = [[self.K(1)]]
        for j in range(self.m):
            p = powers[-1]
            powers.append([self.a*(p[i] if i<len(p) else 0) +
                           (self.shift(p[i-1], -1) if i else 0)
                           for i in range(j+2)])
        self.V = [sum((powers[j][i]*self.Uj[j] for j in range(i,self.m+1)),
                      matrix(self.K,self.r,self.r)) for i in range(self.m+1)]
        self.T = matrix(self.K,self.n,self.n)
        for i in range(self.n-self.r): self.T[i,i+self.r] = 1
        for l in range(self.m+1):
            block = self.V[self.m-l].apply_map(lambda c:self.shift(c,self.m))
            if l==self.m: block -= self.shift(self.lam,self.m)*matrix.identity(self.K,self.r)
            block /= self.shift(self.beta,self.m)
            for i in range(self.r):
                for j in range(self.r): self.T[self.n-self.r+i,l*self.r+j] = block[i,j]

    def shift(self,c,j=1):
        return self.K(c)(s=self.q**j*self.s)

    def at(self,c,k):
        c = self.K(c)
        def sub(p):
            return sum((self.base(a)*self.bt**(i-4*k*j)
                        for (i,j),a in p.dict().items()),self.base(0))
        den = sub(c.denominator())
        if not den: raise ValueError('coefficient undefined at index %s'%k)
        return sub(c.numerator())/den

    def regular(self,c,nonzero=False):
        c = self.K(c)
        P = PolynomialRing(self.base,'s'); s = P.gen()
        def check(p):
            f=P(sum(self.base(a)*self.bt**i*s**j for (i,j),a in p.dict().items()))
            return orbit_nonzero(f,-4)
        out={'denominator':check(c.denominator())}
        if nonzero: out['numerator']=check(c.numerator())
        return out

    def verify_transition(self):
        """Expand original equation at k+m on independent free vectors."""
        def at(k): return matrix(self.K,self.r,self.n+self.r,
                                lambda i,j:self.K(j==k*self.r+i))
        cache={}
        def zp(j,k):
            if (j,k) not in cache:
                cache[j,k] = at(k) if j==0 else self.shift(self.a,k)*zp(j-1,k)+zp(j-1,k-1)
            return cache[j,k]
        rhs=sum((self.Uj[j]*zp(j,self.m) for j in range(self.m+1)),
                matrix(self.K,self.r,self.n+self.r))
        rhs=(rhs-self.shift(self.lam,self.m)*at(self.m))/self.shift(self.beta,self.m)
        if rhs[:,self.n:]!=0 or rhs[:,:self.n]!=self.T[self.n-self.r:,:]:
            raise ValueError('transition differs from original Newton equation')
        for i in range(self.n-self.r):
            if list(self.T.row(i)) != [self.K(j==i+self.r) for j in range(self.n)]:
                raise ValueError('invalid state shift block')
        return True

    def prefix(self,count,store=None,task=None):
        """Actual trace prefix, computed without H or A; zero extension at k<0."""
        values=[]; zero=vector(self.base,self.r)
        cache={}
        def zp(j,k):
            if k<0:return zero
            if (j,k) not in cache:
                cache[j,k]=values[k] if j==0 else self.at(self.a,k)*zp(j-1,k)+zp(j-1,k-1)
            return cache[j,k]
        for k in range(count):
            old=store.get(task,'actual_trace_vector',k) if store else None
            if old is not None:
                value=vector(self.base,old)
            elif k==0:value=self.initial
            else:
                j=k-1
                rhs=sum((U.apply_map(lambda c:self.at(c,j))*zp(h,j)
                         for h,U in enumerate(self.Uj)),zero)
                value=(rhs-self.at(self.lam,j)*values[j])/self.at(self.beta,j)
            values.append(value)
            if store:store.put(task,'actual_trace_vector',k,list(map(str,value)))
        return values

    def advance(self,row,matrix=None):
        """One dependent orbit step, independent coordinate dot products."""
        T=self.T if matrix is None else matrix
        shifted=[self.shift(c) for c in row]
        def coordinate(j):return str(sum((c*T[i,j] for i,c in enumerate(shifted) if c and T[i,j]),self.K(0)))
        return vector(self.K,ordered_map('ore-updates',coordinate,range(T.ncols())))

    def observe(self,operator):
        row=vector(self.K,self.n);row[0]=1
        result=vector(self.K,self.n)
        last=len(operator)-1
        while last>=0 and not operator[last]:last-=1
        for i,c in enumerate(operator[:last+1]):
            result+=self.K(c)*row
            if i<last:row=self.advance(row)
        return result

    def left_multiple(self,H,store,task,progress=print):
        """Find R with R H observation=0 in at most n shifts; save every orbit."""
        old=store.get(task,'left_multiple',0)
        if old is not None:return list(map(self.K,old))
        target=self.observe(H)
        if not any(target):
            relation=[self.K(1)]
        else:
            denominator=lcm([c.denominator() for c in self.T.list()])
            Tp=matrix(self.B,self.T*denominator)
            def normalize(row):
                den=lcm([c.denominator() for c in row])
                p=vector(self.B,[self.B(c*den) for c in row]);content=gcd(list(p))
                if not content:return p,self.K(1)
                return vector(self.B,[c//content for c in p]),self.K(content)/den
            rows=[];scales=[];current,scale=normalize(target)
            for j in range(self.n+1):
                old=store.get(task,'orbit',j)
                if old is not None:
                    current=vector(self.B,old['row']);scale=self.K(old['scale'])
                else:store.put(task,'orbit',j,{'row':list(map(str,current)),'scale':str(scale)})
                rows.append(current);scales.append(scale)
                independent=False
                if j<self.n:
                    F=GF(1000003)
                    for tv,sv in ((2,3),(3,2)):
                        probe=matrix(F,[[F(c(tv,sv)) for c in row] for row in rows]).transpose()
                        if probe.rank()==len(rows):independent=True;break
                progress('ORBIT %s/%s independent=%s'%(j,self.n,independent))
                if not independent:
                    candidates=matrix(self.K,rows).transpose().right_kernel().basis()
                    w=next((w for w in candidates if w[-1]),None)
                    if w is not None:
                        relation=[self.K(c)/g for c,g in zip(w,scales)]
                        common=lcm([c.denominator() for c in relation])
                        relation=[self.K(c*common) for c in relation]
                        if sum((c*g*vector(self.K,p) for c,g,p in zip(relation,scales,rows)),vector(self.K,self.n))!=0:
                            raise ValueError('invalid exact dependence')
                        break
                next_saved=store.get(task,'orbit',j+1)
                if next_saved is None:
                    current,g=normalize(self.advance(current,Tp))
                    scale=self.shift(scale)*g/denominator
            else:raise ArithmeticError('finite-dimensional dependence not found')
        store.put(task,'left_multiple',0,list(map(str,relation)))
        return relation


def ore_product(a,b,shift,zero):
    K=zero.parent()
    def coefficient(k):
        return str(sum((a[i]*shift(b[k-i],i) for i in range(len(a)) if 0<=k-i<len(b)),zero))
    return list(map(K,ordered_map('ore-products',coefficient,range(len(a)+len(b)-1))))


def ore_divide(a,b,shift,zero):
    if not b or not b[-1]:raise ValueError('nonzero divisor required')
    rem=list(a);quot=[zero]*max(0,len(a)-len(b)+1)
    while rem and not rem[-1]:rem.pop()
    while len(rem)>=len(b):
        i=len(rem)-len(b);c=rem[-1]/shift(b[-1],i);quot[i]+=c
        K=zero.parent()
        updated=ordered_map('ore-updates',lambda j:str(rem[i+j]-c*shift(b[j],i)),range(len(b)))
        rem[i:i+len(b)]=list(map(K,updated))
        while rem and not rem[-1]:rem.pop()
    return quot,rem
