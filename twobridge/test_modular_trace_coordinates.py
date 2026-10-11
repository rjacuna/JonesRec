"""Exercise the entire degree-18 triangular interpolation grid over GF(p)."""
from sage.all import GF,PolynomialRing
from six_three_modular_moments import specialize_rules
from six_three_fused_slide import reconstruct
from fusion_tangle import annular_basis_matrix

field,a=specialize_rules(1000003,2)
X=PolynomialRing(field,'u');u=X.gen();Y=PolynomialRing(X,'y');y=Y.gen()
for degree in (0,7,18):
    p=sum(field(1+i+3*j)*u**i*y**j for i in range(degree+1) for j in range(degree+1-i))
    values={(i,j):p(y=-(a**(4*j+2)+a**(-4*j-2)))(u=(a**(2*i+2)+a**(-2*i-2))**2)
            for i in range(degree+1) for j in range(i+1)}
    assert reconstruct(values,degree)==p
    bad=dict(values);bad[degree,degree]+=1
    assert reconstruct(bad,degree)!=p
C=annular_basis_matrix(7,field)
assert C.det()==1
ordinary=[u**j*y**j+u**(6-j) for j in range(7)]
colored=[sum(ordinary[i]*C[i,j] for i in range(7)) for j in range(7)]
inverse=C.inverse()
assert [sum(colored[i]*inverse[i,j] for i in range(7)) for j in range(7)]==ordinary
print('PASS complete degree-18 coordinate interpolation, input corruption rejection, and colored-core basis conversion')
