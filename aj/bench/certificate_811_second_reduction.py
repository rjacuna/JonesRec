#!/usr/bin/env python3
"""Exact second-label differences for the source in manual M121--M128.

This module is field arithmetic, without a finite-field producer or an
annihilation assumption. Large symbolic uses require memory_guard.py.
"""
from math import comb
from fractions import Fraction as F

from certificate_811_spectral_normalform import (
    add, scale, rowmul, root, moment_h_parts, moment_h_closure,
    moment_h_inverse_row, matrix_product, matadd, scale_matrix, eye,
    whole_target_interior, whole_target_endpoint, prepare_target_factors,
)


def zrow():
    return [0]*42


def packet():
    return dict(poly=[zrow()],poles={})


def put_poly(out,degree,value):
    while len(out['poly'])<=degree:
        out['poly'].append(zrow())
    out['poly'][degree]=add(out['poly'][degree],value)


def put_pole(out,key,order,value):
    key=tuple(key)+(order,)
    out['poles'][key]=add(out['poles'].get(key,zrow()),value)


def monomial_pole(out,degree,key,order,row,q,N):
    """Expand H^degree/(1-H/R)^order using H=R*(1-z)."""
    R=root(q,N,key)
    for j in range(degree+1):
        factor=R**degree*(-1)**j*comb(degree,j)
        if j<order:
            put_pole(out,key,order-j,scale(factor,row))
        else:
            for k in range(j-order+1):
                coefficient=factor*comb(j-order,k)*(-1/R)**k
                put_poly(out,k,scale(coefficient,row))


def add_packet(out,other,factor=1):
    for j,row in enumerate(other['poly']):
        put_poly(out,j,scale(factor,row))
    for key,row in other['poles'].items():
        put_pole(out,key[:2],key[2],scale(factor,row))


def evaluate(q,N,H,out):
    value=zrow()
    for row in reversed(out['poly']):
        value=add(scale(H,value),row)
    for key,row in out['poles'].items():
        value=add(value,scale(1/(1-H/root(q,N,key[:2]))**key[2],row))
    return value


def scalar_poly_mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out


def scalar_poly_value(poly,H):
    value=0
    for c in reversed(poly):value=value*H+c
    return value


def scalar_poly_derivative(poly):
    return [j*poly[j] for j in range(1,len(poly))]


def row_poly_value(poly,H):
    value=zrow()
    for c in reversed(poly):value=add(scale(H,value),c)
    return value


def target_packet(q,N,coefficients,on_node=None):
    """Exact univariate-H reconstruction, with the proved M129 degree bound.

    q,N and all operator coefficients remain in the coefficient field.
    The required number of nodes is 5*r+4 at order r. In particular these
    are not samples of the Jones sequence or finite-field witnesses.
    """
    r=len(coefficients)-1
    factors=[(('minus',p),2) for p in range(1,r+1)]
    factors += [(('plus',p),1) for p in range(1,r+2)]
    denominator=[q**0]
    for key,multiplicity in factors:
        for _ in range(multiplicity):
            denominator=scalar_poly_mul(denominator,[1,-1/root(q,N,key)])
    degree=5*r+3
    color_factors=prepare_target_factors(q,N,coefficients)
    values=[]
    for i in range(degree+1):
        H=-q**0*(i+1)
        values.append(scale(scalar_poly_value(denominator,H),
                            whole_target_interior(q,N,H,coefficients,color_factors)))
        if on_node is not None:on_node(i+1,degree+1)
    # Newton forward differences at x=-H-1=0,1,...,degree.
    numerator=[zrow() for _ in range(degree+1)]
    basis=[q**0]
    for j in range(degree+1):
        for k,c in enumerate(basis):numerator[k]=add(numerator[k],scale(c,values[0]))
        values=[add(values[i+1],scale(-1,values[i])) for i in range(len(values)-1)]
        if j<degree:
            basis=scalar_poly_mul(basis,[-q**0,-q**0/(j+1)])
            # binomial(-H-1,j+1)/binomial(-H-1,j)=(-H-1-j)/(j+1)
            # The constant factor above is -1 at every j, as required.
    out=packet()
    # Principal parts use the value and first derivative after removing
    # one root's denominator factor. Only minus roots can be double.
    derivative=[scale(j,numerator[j]) for j in range(1,len(numerator))]
    for key,multiplicity in factors:
        R=root(q,N,key)
        other=[q**0]
        for second,second_multiplicity in factors:
            if second==key:continue
            for _ in range(second_multiplicity):
                other=scalar_poly_mul(other,[1,-1/root(q,N,second)])
        d=scalar_poly_value(other,R)
        y=row_poly_value(numerator,R)
        put_pole(out,key,multiplicity,scale(1/d,y))
        if multiplicity==2:
            yp=row_poly_value(derivative,R)
            dp=scalar_poly_value(scalar_poly_derivative(other),R)
            put_pole(out,key,1,scale(-R,add(scale(1/d,yp),scale(-dp/(d*d),y))))
    # Polynomial long division gives the proper rational part's complement.
    remainder=[list(row) for row in numerator]
    for j in range(len(numerator)-len(denominator),-1,-1):
        row=scale(1/denominator[-1],remainder[j+len(denominator)-1])
        put_poly(out,j,row)
        for k,c in enumerate(denominator):
            remainder[j+k]=add(remainder[j+k],scale(-c,row))
    return out


def endpoint_restriction_matrix(q,N):
    """Psi(s,s) as eight one-index moments and the actual corner Gamma_s.

    Moment order for each outside index is: 1, (1-K/N)^-1,
    (1-qNK)^-1, (1-q^2 NK)^-1. All sums stop at k=s-1.
    """
    a=q*q*N
    L1=1/(q*N)
    L2=1/a
    c=q*q*N*N/(1-q*N)
    lam=(1-N)*(1-q*N)/(q*N)
    rows=[]
    for pole,slot in ((None,0),(N,1),(L2,3)):
        for alpha in range(2):
            for middle in range(3):
                for beta in range(2):
                    row=[0]*9
                    right=-1/a if beta==0 else 1
                    if middle==2:
                        row[4*alpha+slot]=right
                    else:
                        factor=right*c*(lam if middle==1 else 1)
                        if pole is None:
                            row[4*alpha+2]=factor
                        else:
                            row[4*alpha+slot]=factor/(1-pole/L1)
                            row[4*alpha+2]=factor/(1-L1/pole)
                    rows.append(row)
    rows += [[0]*9,[0]*9]
    for beta in range(2):
        factor=-q**3*N**3/(1-q*N*N)*(-1/a if beta==0 else 1)
        row=[0]*9
        for alpha,left in enumerate((1,a)):
            row[4*alpha+1]=factor*left
            row[4*alpha+2]=-q*N*N*factor*left
        rows.append(row)
    rows += [[0]*8+[-1/a],[0]*8+[1]]
    return rows


def endpoint_restriction(q,N,row):
    return rowmul(row,endpoint_restriction_matrix(q,N))


def endpoint_evaluated_row(q,N,row):
    """Reduce a 42-row endpoint to two singular moments and five explicit values.

    Output basis: Y0_N, Y1_N, P_s, Z_s, V_s, Gamma_s, 1, where
    P_s=(q;q)_(2s+1)/(q;q)_s^2, Z_s=q^(s(s+2))*P_s,
    V_s=Z_s*W_+(s). These are independently defined source expressions.
    """
    a=q*q*N
    A=q*N
    d1=1-q*N*N
    d2=1-q*q*N*N
    # Rows of the nine-state endpoint basis in the stated seven-state basis.
    matrix=[
        [0,0,-1,q,0,a,0],
        [1,0,0,0,0,0,0],
        [0,0,0,0,-1,a/d1,0],
        [0,0,0,-1/(q*q*N*N),-(1-A)**2/(q**3*N*N),a/d2,
         (1-A)/(q**3*N*N*(1+A))],
        [0,0,(1-A)**2/(q*q*N*(1-q)),0,0,-1,0],
        [0,1,0,0,0,0,0],
        [0,0,1/(q*q*N),0,0,-1/d1,0],
        [0,0,1/(q**3*N),0,0,-1/d2,-(1-A)/(q**3*N*(1+A))],
        [0,0,0,0,0,1,0],
    ]
    return rowmul(endpoint_restriction(q,N,row),matrix)


def endpoint_explicit_row(q,N,row):
    """M132: coefficient row on seven explicitly evaluated scalar sequences.

    Basis: T_s, Gamma_s*(2*H_s-H_(2s+1)), P_s, Z_s, V_s, Gamma_s, 1.
    T_s is the single inverse-factorial Gaussian sum in M132; H_s is the
    finite q-harmonic sum. Neither refers to Jones values or a guessed law.
    """
    u,v,p,z,w,g,c=endpoint_evaluated_row(q,N,row)
    a=q*q*N
    return [u,v-a*u,p+v*N/q,z,w,g+v-a*u/(1-q*N*N),c]


def endpoint_explicit_values(q,s):
    """Direct product/one-index-sum definitions used for small source audits."""
    from math import prod
    poch=lambda n:prod((1-q**j for j in range(1,n+1)),start=q**0)
    N=q**s
    P=poch(2*s+1)/poch(s)**2
    Z=q**(s*(s+2))*P
    W=q**(-s*(s+2))*poch(s)**2*sum((q**(k*k)/poch(k)**2 for k in range(s+1)),q*0)
    G=q**(-s*(s+1)-2)*P*P
    harmonic=lambda n:sum((1/(1-q**j) for j in range(1,n+1)),q*0)
    T=q**(s*(s+3))*P/poch(s)**2*sum(
        ((1-q**(2*j+1))*q**(-2*j*j-3*j)*poch(s+j)*poch(s-j-1)
         for j in range(s)),q*0)
    return [T,G*(2*harmonic(s)-harmonic(2*s+1)),P,Z,Z*W,G,q**0]


def endpoint_color_matrix(q,N):
    """M135: exact color shift of the seven explicit endpoint sequences.

    For the column B=(T,G*h,P,Z,V,G,1), B(s+1)=matrix*B(s).
    The T row follows from the displayed finite primitive in M135;
    the other rows follow from product ratios and the proved M98 birth
    identity. This is not an assumed recurrence for Jones or its error.
    """
    cp=(1+q*N)*(1-q**3*N*N)/(1-q*N)
    cg=cp*cp/(q*q*N*N)
    at=q**4*N*N*cp/(1-q*N)**2
    dh=2/(1-q*N)-1/(1-q*q*N*N)-1/(1-q**3*N*N)
    out=[[0]*7 for _ in range(7)]
    out[0][0]=at
    out[0][3]=at*q*q*N*N
    out[0][5]=at*q*q*N*(1-2*q*N*N)/(1-q*N*N)
    out[1][1]=cg
    out[1][5]=cg*dh
    out[2][2]=cp
    out[3][3]=q**3*N*N*cp
    out[4][3]=q*cp
    out[4][4]=(1-q*N)**2*cp
    out[5][5]=cg
    out[6][6]=q**0
    return out


def endpoint_recursive_values(q,s):
    """Evaluate the proven endpoint formulas without their nested sums."""
    values=[q*0,-(1-q)/(q*q),1-q,1-q,1-q,(1-q)**2/(q*q),q**0]
    N=q**0
    for _ in range(s):
        matrix=endpoint_color_matrix(q,N)
        values=[sum((x*y for x,y in zip(row,values)),q*0) for row in matrix]
        N*=q
    return values


def future_profile(q,N,key,order,v,parts):
    """D[(1-H)^2*v/(1-H/R)^order] with every principal part retained."""
    kind,p=key
    shifted=(kind,p-1 if kind=='minus' else p+1)
    T=root(q,N,shifted)
    out=packet()
    for j,matrix in enumerate(parts['poly']):
        monomial_pole(out,j,shifted,order,rowmul(v,matrix),q,N)
    bases={'n':('minus',0),'l1':('plus',1),'l2':('plus',2)}
    for name,A in parts['roots'].items():
        base=bases[name]
        row=rowmul(v,parts['poles'][name])
        if base==shifted:
            put_pole(out,base,order+1,row)
            continue
        put_pole(out,base,1,scale(1/(1-A/T)**order,row))
        d,e=1-T/A,T/A
        for j in range(1,order+1):
            put_pole(out,shifted,j,scale((-e)**(order-j)/d**(order-j+1),row))
    for j,c in enumerate((-1,2,-1)):
        monomial_pole(out,j,key,order,scale(c,v),q,N)
    return out


def polynomial_profile(q,N,degree,v,parts):
    """D[H^(degree-2)*(1-H)^2*v], for degree at least two."""
    assert degree>=2
    out=packet()
    m=degree-2
    for j,matrix in enumerate(parts['poly']):
        put_poly(out,m+j,scale(q**m,rowmul(v,matrix)))
    bases={'n':('minus',0),'l1':('plus',1),'l2':('plus',2)}
    for name,matrix in parts['poles'].items():
        monomial_pole(out,m,bases[name],1,scale(q**m,rowmul(v,matrix)),q,N)
    for j,c in enumerate((-1,2,-1)):
        put_poly(out,m+j,scale(c,v))
    return out


def leading_inverse(q,degree,matrix,kind):
    """Inverse of q^degree*M(infinity)-I on one diagonal block."""
    a=q**degree
    n=len(matrix)
    if kind=='edge':
        return scale_matrix(1/(a-1),eye(n))
    if kind=='double':
        return matadd(scale_matrix(-1,eye(n)),scale_matrix(a/(a/q-1),matrix))
    # M satisfies M*(M-I/q)*(M-I)=0. These two spectral projectors
    # are explicit polynomials, so no pivot search is involved.
    middle=scale_matrix(1/((1/q)*(1/q-1)),
                        matrix_product(matrix,matadd(matrix,scale_matrix(-1,eye(n)))))
    last=scale_matrix(1/(1-1/q),
                      matrix_product(matrix,matadd(matrix,scale_matrix(-1/q,eye(n)))))
    return matadd(scale_matrix(-1,eye(n)),
                  matadd(scale_matrix((a/q)/(a/q-1),middle),scale_matrix(a/(a-1),last)))


def reduce(q,N,initial,max_future,parts=None):
    """Remove future poles and degrees >=2, with an exact upper-edge row.

    The input must be regular at H=N. Output poles at N are used only on
    h<s, never evaluated at h=s. Both original top and every flux are kept.
    """
    parts=parts or moment_h_parts(q,N)
    out=packet()
    add_packet(out,initial)
    endpoint=evaluate(q,N,N,initial)
    profiles=[]
    for p in range(max_future,0,-1):
        key=('minus',p)
        orders=[k[2] for k in out['poles'] if k[:2]==key]
        for order in range(max(orders,default=0),0,-1):
            row=out['poles'].get(key+(order,),zrow())
            if not any(row): continue
            R=root(q,N,key)
            v=scale(-1/(1-R)**2,row)
            delta=future_profile(q,N,key,order,v,parts)
            add_packet(out,delta,-1)
            assert not any(out['poles'][key+(order,)])
            endpoint=add(endpoint,scale((1-N)**2/(1-N/R)**order,v))
            profiles.append((key,order,v))
    for p in range(max_future+1,2,-1):
        removed=('plus',p)
        orders=[k[2] for k in out['poles'] if k[:2]==removed]
        for order in range(max(orders,default=0),0,-1):
            row=out['poles'].get(removed+(order,),zrow())
            if not any(row): continue
            T=root(q,N,removed)
            v=scale(1/(1-q*T)**2,moment_h_inverse_row(q,N,T,row))
            key=('plus',p-1)
            R=root(q,N,key)
            delta=future_profile(q,N,key,order,v,parts)
            add_packet(out,delta,-1)
            assert not any(out['poles'][removed+(order,)])
            endpoint=add(endpoint,scale((1-N)**2/(1-N/R)**order,v))
            profiles.append((key,order,v))
    # The cubic term maps only from the double block into the core. This
    # order is essential: each step can increase a later block's degree.
    for kind,indices in (('double',range(36,40)),('core',range(36)),('edge',range(40,42))):
        leading=[[parts['poly'][2][i][j]/q**2 for j in indices] for i in indices]
        for degree in range(len(out['poly'])-1,1,-1):
            row=[out['poly'][degree][i] for i in indices]
            if not any(row): continue
            small=rowmul(row,leading_inverse(q,degree,leading,kind))
            v=zrow()
            for i,c in zip(indices,small):v[i]=c
            delta=polynomial_profile(q,N,degree,v,parts)
            add_packet(out,delta,-1)
            assert not any(out['poly'][degree][i] for i in indices)
            endpoint=add(endpoint,scale(N**(degree-2)*(1-N)**2,v))
            profiles.append((('degree',degree),0,v))
    out['poles']={k:r for k,r in out['poles'].items() if any(r)}
    while len(out['poly'])>1 and not any(out['poly'][-1]):out['poly'].pop()
    assert len(out['poly'])<=2
    assert all(k[:2] in (('minus',0),('plus',1),('plus',2)) for k in out['poles'])
    return out,endpoint,profiles


def audit():
    from math import prod
    from certificate_811_spectral_normalform import source_fixture,actual_moments
    checks=0
    reconstruction_checks=0
    endpoint_checks=0
    explicit_endpoint_checks=0
    for q,N in ((F(1,4),F(1,16)),(F(4,9),F(16,81))):
        parts=moment_h_parts(q,N)
        initial=packet()
        for d in (0,1,4):
            put_poly(initial,d,[F((-1)**i*(i+d+1),i+2) for i in range(42)])
        for key,order in ((('minus',1),1),(('minus',3),2),(('plus',4),1)):
            put_pole(initial,key,order,[F(i+order+1,i+3) for i in range(42)])
        reduced,endpoint,profiles=reduce(q,N,initial,3,parts)
        flux=zrow()
        for key,order,v in profiles:
            if key[0]=='degree':
                value=N**(key[1]-2)*(1-N)**2
            else:
                value=(1-N)**2/(1-N/root(q,N,key))**order
            flux=add(flux,scale(value,v))
        assert endpoint==add(evaluate(q,N,N,initial),flux)
        checks+=42
        for H in (F(2,3),F(5,7)):
            rhs=evaluate(q,N,H,reduced)
            for key,order,v in profiles:
                if key[0]=='degree':
                    f=lambda x:x**(key[1]-2)*(1-x)**2
                else:
                    R=root(q,N,key)
                    f=lambda x:(1-x)**2/(1-x/R)**order
                delta=add(rowmul(scale(f(q*H),v),moment_h_closure(q,N,H)),scale(-f(H),v))
                rhs=add(rhs,delta)
            assert rhs==evaluate(q,N,H,initial)
            checks+=42
    for r in (0,1,2):
        q,N=F(1,4),F(1,16)
        coefficients=[F((-1)**i*(i+1),i+2) for i in range(r+1)]
        reconstructed=target_packet(q,N,coefficients)
        for H in (F(2,3),F(5,7)):
            assert evaluate(q,N,H,reconstructed)==whole_target_interior(q,N,H,coefficients)
            reconstruction_checks+=42
    for v in (F(2),F(3,2)):
        q=v**-2
        source=source_fixture(v,return_source=True)
        for s in range(5):
            N=q**s
            poch=lambda n:prod((1-q**i for i in range(1,n+1)),start=F(1))
            P=poch(2*s+1)/poch(s)**2
            Z=q**(s*(s+2))*P
            W=q**(-s*(s+2))*poch(s)**2*sum((q**(k*k)/poch(k)**2 for k in range(s+1)),F(0))
            singular=[sum((source(s,k,s)[(alpha*3+2)*2+1]/(1-q**k/N)
                           for k in range(s)),F(0)) for alpha in range(2)]
            values=singular+[P,Z,Z*W,source(s,s,s)[11],F(1)]
            explicit_values=endpoint_explicit_values(q,s)
            expected=actual_moments(v,s,s,source)
            for i,row in enumerate(eye(42)):
                reduced=endpoint_evaluated_row(q,N,row)
                assert sum((x*y for x,y in zip(reduced,values)),F(0))==expected[i]
                endpoint_checks+=1
                explicit_row=endpoint_explicit_row(q,N,row)
                assert sum((x*y for x,y in zip(explicit_row,explicit_values)),F(0))==expected[i]
                explicit_endpoint_checks+=1
    return dict(exact_coordinate_checks=checks,target_reconstruction_coordinates=reconstruction_checks,
                actual_endpoint_coordinates=endpoint_checks,raw_operator_evaluated=False,
                explicit_endpoint_coordinates=explicit_endpoint_checks,annihilation_proved=False)


if __name__=='__main__':
    import json
    print(json.dumps(audit(),indent=2))
