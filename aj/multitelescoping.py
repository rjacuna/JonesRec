"""Finite rational ansatz for several summation variables, with exact checking.

A failed ansatz is not a nonexistence result. Source support and every boundary
remain separate obligations. This module never labels an algebraic identity
as a global annihilation certificate.
"""
from sage.all import matrix,lcm,prod,GF,PolynomialRing,gcd,vector
from itertools import product


def fraction_free_kernel(M):
    """Clear row denominators, then use Singular's polynomial Bareiss method.

    Column permutations are restored and every returned vector is checked
    against the original rational matrix. This only changes exact algebra.
    """
    K=M.base_ring();B=K.ring()
    rows=[]
    for row in M.rows():
        d=lcm([c.denominator() for c in row])
        p=[B(d*c) for c in row];content=gcd(p)
        rows.append([c//content for c in p] if content else p)
    E=matrix(B,rows).echelon_form('bareiss')
    permutation=list(E.swapped_columns())
    permutation += [i for i in range(M.ncols()) if i not in permutation]
    result=[]
    for w in E.change_ring(K).right_kernel().basis():
        v=vector(K,M.ncols())
        for i,j in enumerate(permutation): v[j]=w[i]
        if any(M*v): raise ArithmeticError('fraction-free kernel verification failed')
        result.append(v)
    return result


def triangular_certificate_kernel(M,coefficient_count):
    """Eliminate certificate coefficients in increasing monomial degree.

    Applicable when each equation introduces at most one new certificate
    coefficient. Refuse other shapes instead of guessing missing equations.
    The remaining kernel has only telescoper coordinates.
    """
    K=M.base_ring();n=coefficient_count;solved={};constraints=[]
    for row in M.rows():
        unknown=[j for j in range(n,M.ncols()) if row[j] and j not in solved]
        if len(unknown)>1: raise ValueError('certificate system is not triangular in this support')
        expression=vector(K,row[:n])
        for j,v in solved.items():
            if row[j]: expression+=row[j]*v
        if unknown:
            j=unknown[0];solved[j]=-expression/row[j]
        elif any(expression): constraints.append(expression)
    if len(solved)!=M.ncols()-n: raise ValueError('unresolved certificate-only directions')
    small=matrix(K,constraints) if constraints else matrix(K,0,n)
    result=[]
    for a in small.right_kernel().basis():
        v=vector(K,list(a)+[solved[j].dot_product(a) for j in range(n,M.ncols())])
        if any(M*v): raise ArithmeticError('triangular kernel verification failed')
        result.append(v)
    return result


def restore_gauge(original,reduced,result,embed):
    """Transport an interior certificate after removing a summation-independent factor.

    `embed` maps reduced rational functions into original.L. Works for any
    number of summation variables; no knot data or chosen order is used.
    """
    order=len(result['coefficients'])-1
    rel,rho=reduced.relative(order);fullrel,fullrho=original.relative(order)
    if len(rho)!=len(fullrho) or any(embed(r)!=fr for r,fr in zip(rho,fullrho)):
        raise ValueError('gauge changes a summation shift ratio')
    coefficients=[]
    for coefficient,r,fr in zip(result['coefficients'],rel,fullrel):
        c=original.L(embed(reduced.L(coefficient)*r))/fr
        if not c.numerator().is_constant() or not c.denominator().is_constant():
            raise ValueError('removed factor depends on a summation variable')
        coefficients.append(original.K(c))
    certificates=list(map(embed,result['certificates']))
    if not original.verify(coefficients,certificates):
        raise ArithmeticError('restored certificate failed exact substitution')
    return dict(coefficients=coefficients,certificates=certificates,
                status='original_interior_identity_verified',boundaries_certified=False)


class Problem:
    def __init__(self, polynomial_ring, ratio_n, ratios_k, shift_n, shifts_k):
        self.R=polynomial_ring;self.K=self.R.base_ring();self.L=self.R.fraction_field()
        self.rn=self.L(ratio_n);self.rk=list(map(self.L,ratios_k))
        self.sn=shift_n;self.sk=list(shifts_k)
        if len(self.rk)!=self.R.ngens() or len(self.sk)!=len(self.rk):
            raise ValueError('one ratio and shift per summation variable required')
        shifts=[self.sn]+self.sk;ratios=[self.rn]+self.rk
        for i in range(len(ratios)):
            for j in range(i):
                if ratios[j]*shifts[j](ratios[i])!=ratios[i]*shifts[i](ratios[j]):
                    raise ValueError('noncommuting supplied shift ratios')
    def advance(self,f,n):
        for _ in range(n): f=self.sn(f)
        return f
    def relative(self,order):
        rel=[self.L(1)]*(order+1)
        for i in range(order-1,-1,-1): rel[i]=rel[i+1]/self.advance(self.rn,i)
        return rel,[self.advance(r,order) for r in self.rk]
    def verify(self,coefficients,certificates):
        if not coefficients or not any(coefficients) or len(certificates)!=len(self.rk): return False
        rel,rho=self.relative(len(coefficients)-1)
        return (sum(a*t for a,t in zip(coefficients,rel))==
                sum(r*s(b)-b for r,s,b in zip(rho,self.sk,certificates)))
    def identity_terms(self, coefficients, certificates):
        """Verified rational summands for an independent algebra exporter."""
        if not self.verify(coefficients, certificates):
            raise ValueError('invalid interior certificate')
        rel,rho=self.relative(len(coefficients)-1)
        return ([self.L(a)*t for a,t in zip(coefficients,rel)] +
                [t for r,s,b in zip(rho,self.sk,certificates)
                 for t in (-r*s(b), self.L(b))])
    def search(self,order,degree,denominators=None,numerator_support=None,kernel_method='field'):
        """Certificates of total numerator degree <= degree; coefficients in K."""
        if order<0 or degree<0: raise ValueError('nonnegative bounds required')
        rel,rho=self.relative(order)
        ds=denominators or [lcm([x.denominator() for x in rel])]*len(rho)
        if len(ds)!=len(rho) or any(not d for d in ds): raise ValueError('invalid denominators')
        monomials=[prod(x**e for x,e in zip(self.R.gens(),es))
                   for es in product(range(degree+1),repeat=self.R.ngens())
                   if sum(es)<=degree and (numerator_support is None or tuple(es) in numerator_support)]
        bases=[[self.L(m)/d for m in monomials] for d in ds]
        expressions=rel+[-(r*s(b)-b) for r,s,basis in zip(rho,self.sk,bases) for b in basis]
        common=lcm([x.denominator() for x in expressions])
        polys=[self.R(x*common) for x in expressions]
        support=sorted(set().union(*(p.dict().keys() for p in polys)))
        M=matrix(self.K,[[p.dict().get(e,0) for p in polys] for e in support])
        if kernel_method not in ('field','bareiss','triangular'): raise ValueError('unknown kernel method')
        if kernel_method=='bareiss': rows=fraction_free_kernel(M)
        elif kernel_method=='triangular': rows=triangular_certificate_kernel(M,order+1)
        else: rows=M.right_kernel().basis()
        for row in rows:
            a=list(row[:order+1])
            if not any(a): continue
            scale=next(x for x in a if x)
            cert=[];offset=order+1
            for basis in bases:
                cert.append(sum(c*b for c,b in zip(row[offset:offset+len(basis)],basis))/scale)
                offset+=len(basis)
            a=[c/scale for c in a]
            if not self.verify(a,cert): raise ArithmeticError('independent certificate check failed')
            return {'coefficients':a,'certificates':cert,'matrix_shape':M.dimensions(),
                    'status':'algebraic_certificate','boundaries_certified':False}
        return None

    def search_fixed(self,coefficients,degree,denominators=None,numerator_support=None):
        """Prove a supplied operator's interior identity, solving only for fluxes.

        Coefficients must lie in K, independent of summation variables. A
        failed bounded ansatz says nothing about global annihilation. The
        result requires source/support/boundary checking before AnnAll.
        """
        if degree<0: raise ValueError('nonnegative degree required')
        try: coefficients=list(map(self.K,coefficients))
        except (TypeError,ValueError) as exc:
            raise ValueError('operator coefficients must be summation-independent') from exc
        if not coefficients or not any(coefficients):
            raise ValueError('nonzero supplied operator required')
        rel,rho=self.relative(len(coefficients)-1)
        target=sum(a*t for a,t in zip(coefficients,rel))
        if not target:
            certificates=[self.L(0)]*len(rho)
            return dict(coefficients=coefficients,certificates=certificates,
                        matrix_shape=(0,0),status='fixed_operator_interior_identity',
                        pointwise_interior_zero=True,boundaries_certified=False)
        ds=denominators or [lcm([x.denominator() for x in rel])]*len(rho)
        if len(ds)!=len(rho) or any(not d for d in ds):
            raise ValueError('invalid denominators')
        monomials=[prod(x**e for x,e in zip(self.R.gens(),es))
                   for es in product(range(degree+1),repeat=self.R.ngens())
                   if sum(es)<=degree and (numerator_support is None or tuple(es) in numerator_support)]
        bases=[[self.L(m)/d for m in monomials] for d in ds]
        differences=[r*shift(b)-b for r,shift,basis in zip(rho,self.sk,bases) for b in basis]
        common=lcm([x.denominator() for x in [target]+differences])
        rhs=self.R(target*common);polys=[self.R(x*common) for x in differences]
        support=sorted(set(rhs.dict()).union(*(set(p.dict()) for p in polys)))
        M=matrix(self.K,[[p.dict().get(e,0) for p in polys] for e in support])
        rhs=vector(self.K,[rhs.dict().get(e,0) for e in support])
        try: solution=M.solve_right(rhs)
        except ValueError: return None
        if M*solution!=rhs: raise ArithmeticError('fixed operator linear check failed')
        certificates=[];offset=0
        for basis in bases:
            certificates.append(sum(c*b for c,b in zip(solution[offset:offset+len(basis)],basis)))
            offset+=len(basis)
        if not self.verify(coefficients,certificates):
            raise ArithmeticError('fixed operator exact rational identity failed')
        return dict(coefficients=coefficients,certificates=certificates,
                    matrix_shape=M.dimensions(),status='fixed_operator_interior_identity',
                    pointwise_interior_zero=False,boundaries_certified=False)

    def probe(self,order,degree,parameters,prime,denominators=None):
        """Measure a fixed certificate ansatz after exact modular specialization.

        Parameters map every generator of K's polynomial ring to a residue.
        This is a search diagnostic, not a generic nonexistence certificate:
        rank jumps can change the projection onto the telescoper coordinates.
        A certificate pole denominator and a kernel-normalization denominator
        are different objects; this routine does not discover either bound.
        """
        if order<0 or degree<0: raise ValueError('nonnegative bounds required')
        F=GF(prime)
        if not F.is_prime_field(): raise ValueError('prime field required')
        B=self.K.ring()
        if set(parameters)!=set(map(str,B.gens())):
            raise ValueError('supply every coefficient parameter exactly once')
        values=[F(parameters[str(x)]) for x in B.gens()]
        S=PolynomialRing(F,names=self.R.variable_names());L=S.fraction_field()
        def coefficient(c):
            c=self.K(c)
            d=c.denominator().change_ring(F)(*values)
            if not d: raise ValueError('singular coefficient specialization')
            return F(c.numerator().change_ring(F)(*values))/d
        def poly(p): return S({e:coefficient(c) for e,c in p.dict().items()})
        def specialize(f):
            f=self.L(f);d=poly(f.denominator())
            if not d: raise ValueError('singular rational specialization')
            return L(poly(f.numerator()))/d
        rel,rho=self.relative(order)
        ds=denominators or [lcm([x.denominator() for x in rel])]*len(rho)
        if len(ds)!=len(rho) or any(not d for d in ds):
            raise ValueError('invalid denominators')
        ds=list(map(specialize,ds))
        if any(not d for d in ds): raise ValueError('vanishing certificate denominator')
        rel=list(map(specialize,rel));rho=list(map(specialize,rho))
        images=[[specialize(shift(self.L(x))) for x in self.R.gens()] for shift in self.sk]
        monomials=[prod(x**e for x,e in zip(S.gens(),es))
                   for es in product(range(degree+1),repeat=S.ngens()) if sum(es)<=degree]
        expressions=list(rel)
        for r,xs,d in zip(rho,images,ds):
            for m in monomials:
                b=L(m)/d
                shifted=L(b.numerator()(*xs))/L(b.denominator()(*xs))
                expressions.append(-(r*shifted-b))
        common=lcm([x.denominator() for x in expressions])
        polys=[S(x*common) for x in expressions]
        support=sorted(set().union(*(p.dict().keys() for p in polys)))
        M=matrix(F,[[p.dict().get(e,0) for p in polys] for e in support])
        rank=M.rank();cert=M[:,order+1:];cert_rank=cert.rank()
        nullity=M.ncols()-rank
        witness=None
        if order+1-rank+cert_rank:
            row=next(v for v in M.right_kernel().basis() if any(v[:order+1]))
            scale=next(c for c in row[:order+1] if c);row=row/scale
            assert not any(M*row)
            supports=[]
            for j in range(len(rho)):
                offset=order+1+j*len(monomials)
                supports.append([([int(m.degree())] if S.ngens()==1 else list(map(int,m.degrees()))) for m,c in
                                 zip(monomials,row[offset:offset+len(monomials)]) if c])
            witness={'telescoper_coefficients':list(map(int,row[:order+1])),
                     'numerator_supports':supports}
        return {'status':'specialized_ansatz_probe','prime':int(prime),
                'parameters':{str(k):int(F(v)) for k,v in parameters.items()},
                'order_bound':order,'numerator_degree_bound':degree,
                'matrix_shape':list(map(int,M.dimensions())),'rank':int(rank),
                'kernel_dimension':int(nullity),
                'certificate_only_dimension':int(cert.ncols()-cert_rank),
                'telescoper_projection_dimension':int(order+1-rank+cert_rank),
                'generic_nonexistence_certified':False,'boundaries_certified':False,
                'witness':witness}


def from_knot_term(term, outer, summation):
    """Turn an extracted interior shift system into an elimination problem.

    Uneliminated labels remain symbolic parameters. Support guards stay with
    the source and must be discharged separately for any returned telescope.
    """
    from sage.all import PolynomialRing,QQ
    if outer in summation or len(set(summation))!=len(summation):
        raise ValueError('distinct outer and summation variables required')
    used={outer,*summation}
    for name in [outer]+list(summation):
        scalar,parts=term.ratio_factors(name,1)
        for v in scalar.numerator().variables()+scalar.denominator().variables():
            if str(v)!='A': used.add(str(v)[1:])
        for p in parts:
            used.update(map(str,p.variables()))
    retained=[n for n in term.names if n in used and n not in summation]
    base=PolynomialRing(QQ,names=['A']+['X'+n for n in retained])
    K=base.fraction_field();R=PolynomialRing(K,names=['X'+n for n in summation]);L=R.fraction_field()
    images={'A':L(base.gen(0))}
    images.update({'X'+n:L(v) for n,v in zip(retained,base.gens()[1:])})
    images.update({'X'+n:L(v) for n,v in zip(summation,R.gens())})
    xs=[images.get(str(g),L(1)) for g in term.monomials.gens()]
    def convert(f): return L(f.numerator()(*xs))/L(f.denominator()(*xs))
    def ratio(name):
        scalar,parts=term.ratio_factors(name,1)
        result=convert(scalar)
        for p,e in parts.items(): result*=convert(term.quantum_integer(p))**e
        return result
    def sn(f):
        bxs=list(map(K,base.gens()));bxs[retained.index(outer)+1]*=base.gen(0)
        def poly(p):
            return R({e:K(c.numerator()(*bxs))/K(c.denominator()(*bxs)) for e,c in p.dict().items()})
        return L(poly(f.numerator()))/L(poly(f.denominator()))
    def shift_k(i):
        def shift(f):
            rxs=list(map(L,R.gens()));rxs[i]*=base.gen(0)
            return L(f.numerator()(*rxs))/L(f.denominator()(*rxs))
        return shift
    return Problem(R,ratio(outer),[ratio(n) for n in summation],sn,
                   [shift_k(i) for i in range(len(summation))])
