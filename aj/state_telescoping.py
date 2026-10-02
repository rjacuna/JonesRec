"""Fixed-operator fluxes for a source with a finite-dimensional shift state.

Supply an independently proved source state law y(k+1)=M(k)y(k), with y
independent of the outer color. An outer-dependent state needs its own
outer transition and is not covered by this reduction.
This is a component law, not an assumed annihilator for the output sequence.
Only interior algebra is checked here; finite support and endpoints are separate.
"""
from sage.all import matrix, vector, lcm


class StateProblem:
    def __init__(self, scalar_problem, transition, source_coordinate=0):
        if scalar_problem.R.ngens()!=1:
            raise ValueError('one summation coordinate required')
        self.p=scalar_problem
        self.L=scalar_problem.L
        self.K=scalar_problem.K
        self.R=scalar_problem.R
        self.M=matrix(self.L,transition)
        self.d=self.M.nrows()
        if not self.d or self.M.ncols()!=self.d:
            raise ValueError('nonempty square state transition required')
        if not 0<=source_coordinate<self.d:
            raise ValueError('invalid source coordinate')
        self.coordinate=source_coordinate

    def target(self, coefficients):
        coefficients=list(map(self.K,coefficients))
        if not coefficients or not any(coefficients):
            raise ValueError('nonzero fixed operator required')
        rel,rho=self.p.relative(len(coefficients)-1)
        t=vector(self.L,self.d)
        t[self.coordinate]=sum(a*r for a,r in zip(coefficients,rel))
        return t,rho[0]

    def difference(self, flux, rho):
        # Flux is a row: B(k+1) M(k) - B(k).
        B=vector(self.L,flux)
        return rho*vector(self.L,[self.p.sk[0](b) for b in B])*self.M-B

    def verify(self, coefficients, flux):
        if len(flux)!=self.d: return False
        target,rho=self.target(coefficients)
        return self.difference(flux,rho)==target

    def search_fixed(self, coefficients, degree, denominators=None):
        if degree<0: raise ValueError('nonnegative degree required')
        coefficients=list(map(self.K,coefficients));target,rho=self.target(coefficients)
        rel,_=self.p.relative(len(coefficients)-1)
        ds=denominators or [lcm([x.denominator() for x in rel])]*self.d
        if len(ds)!=self.d or any(not d for d in ds):
            raise ValueError('one nonzero denominator per state coordinate required')
        V=self.R.gen();bases=[[self.L(V**j)/d for j in range(degree+1)] for d in ds]
        cols=[]
        for s,basis in enumerate(bases):
            for b in basis:
                B=vector(self.L,self.d);B[s]=b
                cols.append(self.difference(B,rho))
        common=lcm([x.denominator() for x in target]+[x.denominator() for col in cols for x in col])
        polys=[[self.R(x*common) for x in col] for col in cols]
        rhs=[self.R(x*common) for x in target]
        support=[(s,e) for s in range(self.d) for e in sorted(
            set(rhs[s].dict()).union(*(set(col[s].dict()) for col in polys)))]
        A=matrix(self.K,[[col[s].dict().get(e,0) for col in polys] for s,e in support])
        v=vector(self.K,[rhs[s].dict().get(e,0) for s,e in support])
        try: solution=A.solve_right(v)
        except ValueError: return None
        if A*solution!=v: raise ArithmeticError('state linear verification failed')
        width=degree+1
        flux=[sum(c*b for c,b in zip(solution[s*width:(s+1)*width],basis))
              for s,basis in enumerate(bases)]
        if not self.verify(coefficients,flux):
            raise ArithmeticError('state rational verification failed')
        return dict(coefficients=coefficients,flux=flux,matrix_shape=A.dimensions(),
                    status='fixed_operator_state_interior_identity',boundaries_certified=False,
                    source_state_law_certified=False,source_color_invariance_certified=False)
