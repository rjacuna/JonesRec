"""Exact finite-state intertwiner search for the U-only Newton trace system.

Works over any coefficient field. A candidate scalar recurrence is an input;
finding an intertwiner is not itself an all-index proof: boundary equations,
regularity, and the independently computed initial vector must also be checked.
A bounded search failure makes no nonexistence claim.
"""
from sage.all import matrix,identity_matrix,lcm,vector


class NewtonTraceSystem:
    def __init__(self,Uj,H,q,v,s):
        self.K=s.parent();self.P=self.K.ring();self.base=self.P.base_ring()
        K=self.K;self.s=s;self.q=K(q);self.v=K(v)
        self.rank=Uj[0].nrows();self.order=len(H)-1
        self.H=list(map(K,H));self.Uj=[matrix(K,U) for U in Uj]
        q=self.q;v=self.v;d=self.order
        self.lam=-(v*s+1/(v*s))
        self.beta=-(q*s-1/(q*s))*(v*q*s-1/(v*q*s))
        self.a=q*s+1/(q*s)
        self.companion=matrix(K,d,d)
        for i in range(d-1):self.companion[i,i+1]=1
        for i in range(d):self.companion[d-1,i]=-self.H[i]/self.H[d]
        m=len(Uj)-1
        self.back=[identity_matrix(K,d)]
        for r in range(1,m+1):
            self.back.append(self.shift(self.companion,-r).inverse()*self.back[-1])
        # Z^j = sum_r z[j][r](s) E^-r, with E^-1 s=(s/q) E^-1.
        zpowers=[[K(1)]]
        for j in range(m):
            previous=zpowers[-1]
            zpowers.append([self.a*(previous[r] if r<len(previous) else 0)+
                            (self.sub(previous[r-1],-1) if r else 0)
                            for r in range(j+2)])
        self.V=[sum((zpowers[j][r]*self.Uj[j] for j in range(r,m+1)),matrix(K,self.rank,self.rank))
                for r in range(m+1)]

    def sub(self,f,j):
        f=self.K(f);return f(s=self.q**j*self.s)

    def shift(self,F,j):return F.apply_map(lambda c:self.sub(c,j))

    def residual(self,F):
        out=self.lam*F+self.beta*self.shift(F,1)*self.companion
        for r,V in enumerate(self.V):out-=V*self.shift(F,-r)*self.back[r]
        return out

    def find(self,max_degree=6,denominator=None):
        """Search A(s) with first row (1,0,...), other rows s^-d..1 / D(s)."""
        K=self.K;s=self.s;P=self.P;base=self.base
        D=K(1) if denominator is None else K(denominator)
        first=matrix(K,self.rank,self.order);first[0,0]=1
        target=-self.residual(first)
        for degree in range(max_degree+1):
            specs=[(i,j,h) for i in range(1,self.rank) for j in range(self.order) for h in range(-degree,1)]
            cols=[]
            for i,j,h in specs:
                trial=matrix(K,self.rank,self.order);trial[i,j]=s**h/D
                cols.append(self.residual(trial).list())
            cols.append(target.list())
            den=lcm([c.denominator() for col in cols for c in col])
            polys=[[P(c*den) for c in col] for col in cols]
            height=1+max(p.degree() for col in polys for p in col)
            rows=self.rank*self.order
            A=matrix(base,[[col[i][h] for col in polys[:-1]] for i in range(rows) for h in range(height)])
            b=vector(base,[polys[-1][i][h] for i in range(rows) for h in range(height)])
            print('intertwiner support',[-degree,0],'linear system',A.dimensions(),flush=True)
            try:coefficients=A.solve_right(b)
            except ValueError:continue
            result=first
            for c,(i,j,h) in zip(coefficients,specs):result[i,j]+=c*s**h/D
            assert self.residual(result)==0
            return result
        return None


def check_twist52():
    import json
    from pathlib import Path
    from sage.all import QQ,PolynomialRing
    record=json.loads((Path(__file__).resolve().parents[1]/'aj/data/twist52_C_trace_solution_1533e619eb16967f.json').read_text())
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen()
    P=PolynomialRing(T,'s');K=P.fraction_field();s=K.gen()
    Z=PolynomialRing(T,'z');U=matrix(Z,record['U_polynomial_in_z'])
    Uj=[matrix(K,4,4,lambda i,j:U[j,i][h]) for h in range(record['degree_U']+1)]
    H=[K(c) for c in record['operator_coefficients']]
    system=NewtonTraceSystem(Uj,H,t**-4,t**-2,s)
    result=system.find(max_degree=2)
    assert result==matrix(K,record['embedding_A'])
    # Check optimized Ore powers against explicit repeated Z action.
    F=matrix(K,4,2,[s**(i+1)/(s+2) for i in range(8)])
    power=F;rhs=matrix(K,4,2)
    for U in Uj:
        rhs+=U*power
        power=system.a*power+system.shift(power,-1)*system.back[1]
    assert system.residual(F)==system.lam*F+system.beta*system.shift(F,1)*system.companion-rhs
    bad=matrix(K,result);bad[1,0]+=1
    assert system.residual(bad)!=0
    print('PASS generic Ore-power builder reproduces exact 5_2 intertwiner; nonconstant test and corruption rejected',flush=True)

def check_uniform_Newton_identity():
    """One rational identity proves the trace action for every Newton index.

    Set x=M^2, q=v^2, u=q^j. Product reindexing gives
      B_j(qx)/B_j(x) = u (x-1)(x-1/(qu))/((x-u)(x-1/q)),
      B_j(x/q)/B_j(x) = u^-1 (x-qu)(x-1)/((x-q)(x-1/u)).
    These follow by cancelling the two endpoint factors in
      B_j(x)=x^-j prod_(l=1)^j (x-q^l)(x-q^-l).
    Multiplication by the normalized quantum-dimension ratios cancels
    x-1 and x-q^+-1. The identity below is precisely
      L B_j = lambda_j B_j + beta_j B_(j-1).
    Thus the formalization can use product reindexing and one rational
    algebra identity, rather than a separate calculation for each j.
    """
    from sage.all import QQ,PolynomialRing
    R=PolynomialRing(QQ,names=('v','u','x'));K=R.fraction_field()
    v,u,x=map(K,R.gens());q=v**2
    lhs=-v*u*(x-1/(q*u))/(x-u)-(x-q*u)/(v*u*(x-1/u))
    lam=-(v*u+1/(v*u))
    beta=-(u-1/u)*(v*u-1/(v*u))
    assert lhs==lam+beta/(x+1/x-u-1/u)
    assert lhs(u=1)==-(v+1/v)
    print('PASS uniform rational Newton trace identity, including j=0',flush=True)


if __name__=='__main__':
    check_uniform_Newton_identity()
    check_twist52()
