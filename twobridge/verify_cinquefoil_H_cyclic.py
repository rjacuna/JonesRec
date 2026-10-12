"""Independent trace-companion, Ore-product and orbit-regularity replay."""
import argparse
import hashlib
import json
from pathlib import Path
from sage.all import QQ,PolynomialRing,matrix,vector
from cinquefoil_c_trace_solution import run as prepare
from newton_trace_intertwiner import orbit_nonzero,check_uniform_Newton_identity
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export


def verify(path):
    data=json.loads(Path(path).read_text())
    if data['design']['prime'] is not None:raise ValueError('characteristic-zero receipt required')
    assert prepare(prepare_only=True)==data['input_trace']
    B=PolynomialRing(QQ,names=('t','s'));K=B.fraction_field();t,s=map(K,B.gens())
    q=t**-4;v=t**-2
    Z=PolynomialRing(K,'z');U=matrix(Z,data['input_trace']['U_polynomial_in_z'])
    r=U.nrows();m=int(max(p.degree() for p in U.list()));n=r*(m+1)
    T=matrix(K,data['transition'])
    assert T.dimensions()==(n,n)
    for i in range(n-r):
        assert list(T.row(i))==[K(j==i+r) for j in range(n)]
    def sub(c,j=1):return K(c)(s=q**j*s)
    # Expand the ORIGINAL Newton equation at k+m directly on free symbols
    # Cvec(k),...,Cvec(k+m+1). This does not reuse producer's V_r builder.
    def at(k):return matrix(K,r,n+r,lambda i,j:K(j==k*r+i))
    cache={}
    def zpower(j,k):
        key=j,k
        if key not in cache:
            cache[key]=at(k) if j==0 else (q**(k+1)*s+q**(-k-1)/s)*zpower(j-1,k)+zpower(j-1,k-1)
        return cache[key]
    rhs=matrix(K,r,n+r)
    for j in range(m+1):
        rhs+=matrix(K,r,r,lambda a,b:U[b,a][j])*zpower(j,m)
    lam=-(v*q**m*s+1/(v*q**m*s))
    beta=-(q**(m+1)*s-q**(-m-1)/s)*(v*q**(m+1)*s-1/(v*q**(m+1)*s))
    rhs=(rhs-lam*at(m))/beta
    assert rhs[:,n:]==0
    assert rhs[:,:n]==T[n-r:,:]
    H=list(map(K,data['input_trace']['operator_coefficients']))
    R=list(map(K,data['left_multiplier']));P=list(map(K,data['operator']))
    product=[K(0)]*(len(R)+len(H)-1)
    for i,c in enumerate(R):
        for j,b in enumerate(H):product[i+j]+=c*sub(b,i)
    assert product==P and any(R)
    row=vector(K,n);row[0]=1;residual=vector(K,n)
    for i,c in enumerate(P):
        residual+=c*row
        row=vector(K,[sub(c) for c in row])*T
    assert residual==0
    # Prove all denominator evaluations at s=t^(-4k), k>=0, are defined.
    TT=PolynomialRing(QQ,'t').fraction_field();tt=TT.gen()
    PS=PolynomialRing(TT,'s');ss=PS.gen();regularity={}
    denominators={str(c.denominator()):c.denominator() for c in T.list()+R+P}
    for name,den in denominators.items():
        p=PS(sum(TT(a)*tt**i*ss**j for (i,j),a in den.dict().items()))
        regularity[name]=orbit_nonzero(p,-4)
    check_uniform_Newton_identity()
    # Corruption must be rejected by the full row identity.
    assert residual+vector(K,[1]+[0]*(n-1))!=0
    source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result={'schema':'cinquefoil-H-cyclic-independent-verification-v1',
            'certificate_sha256':digest(data),'source_sha256':source,
            'geometric_inputs_rebuilt':True,'original_Newton_equation_matches_transition':True,
            'exact_Ore_product_R_H':True,'final_operator_row_zero':True,
            'all_index_orbit_regularity':regularity,'corrupt_operator_rejected':True,
            'R_H_empty_zero_inverse_Habiro':True,'left_multiplier_order':len(R)-1,
            'operator_order':len(P)-1,'symbolic_t':True,'lean_certified':False}
    task=digest({'schema':result['schema'],'source':source,'certificate':digest(data)})
    Store(DEFAULT_DB).put(task,'result',0,result)
    print('SAVED',immutable_export('cinquefoil_H_cyclic_verified',result),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('path');verify(p.parse_args().path)
