"""Exact fixed-operator algebra for a state depending on both color and index.

Source interpretations and singular support transitions are separate obligations.
This class checks matrix compatibility and never certifies a sequence by itself.
"""
from sage.all import matrix, vector, GF, PolynomialRing, lcm
from state_telescoping import StateProblem
from multitelescoping import Problem


class ColorStateProblem(StateProblem):
    def __init__(self, scalar_problem, index_transition, color_transition,
                 source_coordinate=0):
        super().__init__(scalar_problem,index_transition,source_coordinate)
        self.A=matrix(self.L,color_transition)
        if self.A.dimensions()!=self.M.dimensions():
            raise ValueError('state transitions must have the same shape')
        snM=self.M.apply_map(self.p.sn)
        skA=self.A.apply_map(self.p.sk[0])
        if snM*self.A!=skA*self.M:
            raise ValueError('incompatible supplied color/index state transitions')

    def target(self, coefficients):
        """All shifted operator terms relative to the current scalar source."""
        coefficients=list(map(self.K,coefficients))
        if not coefficients or not any(coefficients):
            raise ValueError('nonzero fixed operator required')
        row=vector(self.L,self.d); row[self.coordinate]=1
        target=vector(self.L,self.d); ratio=self.L(1)
        for i,a in enumerate(coefficients):
            target+=a*ratio*row
            if i+1<len(coefficients):
                # y(n+i) = A(n+i-1) ... A(n) y(n).  Advancing
                # the already composed row and appending A(n) preserves
                # this order; row*A(n+i) reverses noncommuting factors.
                row=row.apply_map(self.p.sn)*self.A
                ratio*=self.p.advance(self.p.rn,i)
        return target,self.p.rk[0]

    def backward_reference(self, order):
        """Use the higher-color scalar/state as the common summation reference.

        This is exact rational algebra. The source's backward transitions
        and the regularity of their denominators must still be proved.
        """
        return BackwardColorReference(self,order)

    def probe_fixed(self,coefficients,degree,parameters,prime,denominators):
        """Diagnostic only; specialization never proves generic nonexistence."""
        if degree<0 or len(denominators)!=self.d:
            raise ValueError('nonnegative degree and one denominator per coordinate required')
        F=GF(prime); B=self.K.ring()
        if not F.is_prime_field() or set(parameters)!=set(B.variable_names()):
            raise ValueError('prime field and all coefficient parameters required')
        values=[F(parameters[str(x)]) for x in B.gens()]
        S=PolynomialRing(F,self.R.variable_name()); L=S.fraction_field(); V=S.gen()
        def coeff(c):
            c=self.K(c)
            return F(c.numerator().change_ring(F)(*values))/c.denominator().change_ring(F)(*values)
        def poly(p): return S({e:coeff(c) for e,c in p.dict().items()})
        def spec(f):
            f=self.L(f)
            return L(poly(f.numerator()))/poly(f.denominator())
        target,rho=self.target(coefficients)
        rhs=list(map(spec,target)); rho=spec(rho); M=self.M.apply_map(spec).change_ring(L)
        shifted_variable=spec(self.p.sk[0](self.L(self.R.gen())))
        ds=list(map(spec,denominators)); cols=[]
        for i,d in enumerate(ds):
            for j in range(degree+1):
                b=L(V**j)/d
                shifted=L(b.numerator()(shifted_variable))/b.denominator()(shifted_variable)
                col=[rho*shifted*M[i,t]-(b if i==t else L(0)) for t in range(self.d)]
                cols.append(col)
        common=lcm([x.denominator() for x in rhs]+[x.denominator() for col in cols for x in col])
        rhs=[S(x*common) for x in rhs]; polys=[[S(x*common) for x in col] for col in cols]
        support=[(i,e) for i in range(self.d) for e in sorted(set(rhs[i].dict()).union(
            *(set(col[i].dict()) for col in polys)))]
        A=matrix(F,[[col[i].dict().get(e,0) for col in polys] for i,e in support])
        b=vector(F,[rhs[i].dict().get(e,0) for i,e in support])
        rank=A.rank(); augmented=A.augment(matrix(F,len(b),1,list(b))).rank()
        return dict(degree=degree,parameters=parameters,prime=prime,
                    matrix_shape=list(map(int,A.dimensions())),rank=int(rank),
                    augmented_rank=int(augmented),consistent=rank==augmented,
                    generic_nonexistence_certified=False,boundaries_certified=False)


class BackwardColorReference(StateProblem):
    def __init__(self,source,order):
        if not isinstance(order,int) or order<0:
            raise ValueError('nonnegative reference order required')
        self.original=source;self.order=order
        p=source.p
        advance=lambda x:p.advance(x,order)
        scalar=Problem(source.R,advance(p.rn),[advance(p.rk[0])],p.sn,p.sk)
        super().__init__(scalar,source.M.apply_map(advance),source.coordinate)
        inverse=source.A.inverse()
        self.to_reference=matrix.identity(source.L,source.d)
        ratio=source.L(1)
        for i in range(order):
            self.to_reference*=inverse.apply_map(lambda x:p.advance(x,i))
            ratio*=p.advance(p.rn,i)
        self.to_reference/=ratio

    def target(self,coefficients):
        coefficients=list(coefficients)
        if len(coefficients)-1>self.order:
            raise ValueError('reference color must cover every operator shift')
        current,_=self.original.target(coefficients)
        return current*self.to_reference,self.p.rk[0]

    def transport_flux(self,flux):
        return vector(self.L,flux)*self.to_reference
