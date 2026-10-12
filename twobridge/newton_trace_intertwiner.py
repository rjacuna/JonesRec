"""Exact finite-state intertwiner search for the U-only Newton trace system.

Works over any coefficient field. A candidate scalar recurrence is an input;
finding an intertwiner is not itself an all-index proof: boundary equations,
regularity, and the independently computed initial vector must also be checked.
A bounded search failure makes no nonexistence claim.
"""
from sage.all import ZZ,matrix,identity_matrix,lcm,vector


def orbit_nonzero(f,q_power=-4):
    """Certify f(t,t^(q_power*k)) != 0 for every integer k >= 0.

    f is a polynomial in s over Q(t). Clear coefficient denominators.
    Fix one supported monomial t^a s^b. Unless its exponent collides with
    another supported monomial, its coefficient cannot cancel. Thus only
    finitely many nonnegative integral collision slopes need exact checks.
    This is a support argument, not a sampled-prefix argument.
    """
    if not f:raise ValueError('zero polynomial on the orbit')
    T=f.base_ring();t=T.gen()
    denominator=lcm([c.denominator() for c in f.list()])
    terms=[(int(a),int(b),c) for b,coefficient in enumerate(f.list())
           for a,c in (coefficient*denominator).numerator().dict().items()]
    a,b,_=terms[0];collisions=set()
    for aa,bb,_ in terms[1:]:
        if bb==b:continue
        slope=ZZ(a-aa)/(ZZ(q_power)*(bb-b))
        if slope in ZZ and slope>=0:collisions.add(int(slope))
    for k in sorted(collisions):
        # t is transcendental: combine equal Laurent exponents directly.
        # Repeated fraction-field additions trigger unnecessary polynomial
        # gcds and denominator normalization for large leading coefficients.
        coefficients={}
        for aa,bb,c in terms:
            exponent=aa+q_power*k*bb
            coefficients[exponent]=coefficients.get(exponent,0)+c
        if not any(coefficients.values()):
            raise ValueError('polynomial vanishes at orbit index %s'%k)
    return {'fixed_monomial':[a,b],
            'collision_indices_checked':sorted(collisions),
            'cleared_coefficient_denominator':str(denominator)}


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

    def certify(self,F,initial,q_power=-4):
        """Check an all-index solution of this trace system, with zero extension.

        The first coordinate is the scalar recurrence solution. A caller
        must independently bind U and initial to the actual skein pairing.
        This checker does not assert those geometric bindings or minimality.
        """
        K=self.K;base=self.base;q=self.q;s=self.s;d=self.order
        t=base.gen()
        if q!=t**q_power:raise ValueError('unsupported orbit parameter')
        if self.v not in base or any(c not in base for U in self.Uj for c in U.list()):
            raise ValueError('trace coefficients and v must be independent of s')
        if F.dimensions()!=(self.rank,d) or list(F.row(0))!=[K(1)]+[K(0)]*(d-1):
            raise ValueError('embedding does not retain scalar first coordinate')
        if self.residual(F)!=0:raise ValueError('generic intertwiner identity failed')
        regularity={}
        for name,f in [('H0',self.H[0]),('Hd',self.H[d]),('beta',self.beta)]:
            regularity[name+' numerator']=orbit_nonzero(f.numerator(),q_power)
            regularity[name+' denominator']=orbit_nonzero(f.denominator(),q_power)
        for i,c in enumerate(F.list()):
            regularity['F denominator '+str(i)]=orbit_nonzero(c.denominator(),q_power)
        for i,c in enumerate(self.H):
            regularity['H denominator '+str(i)]=orbit_nonzero(c.denominator(),q_power)
        initial=vector(base,initial)
        seed_matrix=matrix(base,F(s=1))
        if seed_matrix.rank()!=d:raise ValueError('initial vector does not determine scalar seed')
        seed=seed_matrix.solve_right(initial)
        if seed_matrix*seed!=initial:raise ValueError('ambient initial vector mismatch')
        values=list(seed);m=len(self.Uj)-1
        for k in range(m):
            values.append(-sum(self.H[j](s=q**k)*values[k+j] for j in range(d))/self.H[d](s=q**k))
        zero=vector(base,self.rank)
        def at(k):
            return matrix(base,F(s=q**k))*vector(base,values[k:k+d]) if k>=0 else zero
        cache={}
        def zpower(j,k):
            if k<0:return zero
            key=j,k
            if key not in cache:
                cache[key]=at(k) if j==0 else self.a(s=q**k)*zpower(j-1,k)+zpower(j-1,k-1)
            return cache[key]
        boundaries=[]
        for k in range(m):
            lhs=self.lam(s=q**k)*at(k)+self.beta(s=q**k)*at(k+1)
            rhs=sum((matrix(base,U)*zpower(j,k) for j,U in enumerate(self.Uj)),zero)
            if lhs!=rhs:raise ValueError('zero-extension boundary failed at k=%s'%k)
            boundaries.append(k)
        return {'exact_generic_identity':True,'boundary_indices_checked':boundaries,
                'scalar_initial':list(map(str,seed)),'ambient_initial':list(map(str,initial)),
                'orbit_regularity':regularity,
                'all_index_trace_system_solution':True,
                'geometric_binding_claimed':False,'minimality_claimed':False,
                'proof':'For k>=deg_z(U), the generic identity and regular backwards companion propagation prove the trace equation. The listed boundary equations cover the remaining indices, with negative vectors zero. Nonvanishing beta proves forward uniqueness from the ambient initial vector.'}

    def find(self,max_degree=6,denominator=None,initial=None,seed=None):
        """Search A(s), optionally enforcing ambient and boundary constraints.

        The supplied scalar seed is independent input, not a guessed solution
        of H. With initial/seed, all constraints are linear in A's unknown
        coefficients. Without them this returns only an algebraic candidate.
        Use find_certified for a certificate-producing search.
        """
        K=self.K;s=self.s;P=self.P;base=self.base
        D=K(1) if denominator is None else K(denominator)
        first=matrix(K,self.rank,self.order);first[0,0]=1
        target=-self.residual(first)
        if (initial is None)!=(seed is None):
            raise ValueError('supply both ambient initial vector and scalar seed')
        if initial is not None:
            initial=list(map(base,initial));seed=list(map(base,seed))
            if len(initial)!=self.rank or len(seed)!=self.order:
                raise ValueError('wrong ambient vector or scalar seed dimension')
            if initial[0]!=seed[0]:
                raise ValueError('scalar first seed differs from ambient first coordinate')
        def constraints(F):
            if initial is None:return []
            values=list(map(base,seed));m=len(self.Uj)-1
            if len(values)!=self.order:raise ValueError('wrong scalar seed length')
            for k in range(m):
                values.append(-sum(self.H[j](s=self.q**k)*values[k+j] for j in range(self.order))/self.H[-1](s=self.q**k))
            zero=vector(base,self.rank)
            def at(k):
                return matrix(base,F(s=self.q**k))*vector(base,values[k:k+self.order]) if k>=0 else zero
            def zpower(j,k):
                if k<0:return zero
                return at(k) if j==0 else self.a(s=self.q**k)*zpower(j-1,k)+zpower(j-1,k-1)
            out=list(at(0))
            for k in range(m):
                lhs=self.lam(s=self.q**k)*at(k)+self.beta(s=self.q**k)*at(k+1)
                rhs=sum((matrix(base,U)*zpower(j,k) for j,U in enumerate(self.Uj)),zero)
                out+=list(lhs-rhs)
            return out
        first_constraints=constraints(first)
        required=(list(map(base,initial))+[base(0)]*(len(first_constraints)-self.rank)
                  if initial is not None else [])
        for degree in range(max_degree+1):
            specs=[(i,j,h) for i in range(1,self.rank) for j in range(self.order) for h in range(-degree,1)]
            cols=[];constraint_columns=[]
            for i,j,h in specs:
                trial=matrix(K,self.rank,self.order);trial[i,j]=s**h/D
                cols.append(self.residual(trial).list())
                constraint_columns.append(constraints(trial))
            cols.append(target.list())
            den=lcm([c.denominator() for col in cols for c in col])
            polys=[[P(c*den) for c in col] for col in cols]
            height=1+max(p.degree() for col in polys for p in col)
            rows=self.rank*self.order
            A=matrix(base,[[col[i][h] for col in polys[:-1]] for i in range(rows) for h in range(height)])
            b=vector(base,[polys[-1][i][h] for i in range(rows) for h in range(height)])
            if initial is not None:
                extra=matrix(base,len(required),len(specs),lambda i,j:constraint_columns[j][i])
                A=A.stack(extra);b=vector(base,list(b)+[a-c for a,c in zip(required,first_constraints)])
            print('intertwiner support',[-degree,0],'linear system',A.dimensions(),flush=True)
            try:coefficients=A.solve_right(b)
            except ValueError:continue
            result=first
            for c,(i,j,h) in zip(coefficients,specs):result[i,j]+=c*s**h/D
            assert self.residual(result)==0
            if initial is not None and constraints(result)!=required:
                raise ValueError('solver returned an incompatible initial vector or boundary')
            return result
        return None

    def find_certified(self,initial,seed,max_degree=6,denominator=None,q_power=-4):
        """Return a checked embedding and proof checks, or no bounded solution.

        Acceptance always includes the ambient vector, zero-extension
        boundaries and all-index orbit regularity. Geometric provenance of
        the supplied U and initial vector remains the caller's responsibility.
        """
        embedding=self.find(max_degree=max_degree,denominator=denominator,
                            initial=initial,seed=seed)
        if embedding is None:return None
        checks=self.certify(embedding,initial,q_power=q_power)
        if checks['scalar_initial']!=list(map(str,map(self.base,seed))):
            raise ValueError('certified scalar seed differs from independent input')
        return {'embedding':embedding,'checks':checks}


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
    delta=-t**2-t**-2
    certificate=system.certify(result,[delta**i for i in range(4)])
    assert certificate['scalar_initial']==['1',str(-t**-8-t**-16)]
    assert certificate['boundary_indices_checked']==list(range(5))
    for corrupted,initial in [(bad,[delta**i for i in range(4)]),
                               (result,[1,delta+1,delta**2,delta**3])]:
        try:system.certify(corrupted,initial)
        except ValueError:pass
        else:raise AssertionError('corrupt certificate accepted')
    orbit_nonzero(P(1-s/t**4),-4)  # root would require k=-1
    try:orbit_nonzero(P(1-s*t**12),-4)  # root k=3, outside a short prefix
    except ValueError:pass
    else:raise AssertionError('singular orbit accepted')
    print('PASS generic Ore-power builder reproduces exact 5_2 intertwiner; nonconstant test and corruption rejected',flush=True)
    print('PASS all-index trace certificate, finite boundaries and exact orbit support proof; singular orbit rejected',flush=True)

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
