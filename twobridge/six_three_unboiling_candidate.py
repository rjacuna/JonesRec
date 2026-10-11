"""Lift the classical Green multiplier using the exact Newton kernel.

This produces a concrete order-six candidate Rraw*Hstored. Its peripheral
membership is NOT asserted. Rraw=E^2*(Zop^2-4), with
Zop=q*s+q^-1*s^-1+E^-1, is verified in the Ore algebra.
"""
import json,hashlib
from pathlib import Path
from sage.all import QQ,PolynomialRing,LaurentPolynomialRing
from six_three_unboil import read_operator
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB,ROOT
from figure_eight_pipeline import immutable_export


def run():
    ring=LaurentPolynomialRing(QQ,names=('q','s'));q,s=ring.gens()
    def shift(c,i):return ring({(a+i*b,b):v for (a,b),v in ring(c).dict().items()})
    def product(a,b):
        out={}
        for i,c in a.items():
            for j,d in b.items():out[i+j]=out.get(i+j,ring(0))+c*shift(d,i)
        return {i:c for i,c in out.items() if c}
    a=q*s+1/(q*s)
    Zop={0:a,-1:ring(1)};square=product(Zop,Zop);square[0]-=4
    factor=product({2:ring(1)},square)
    assert factor=={0:ring(1),1:shift(a,1)+shift(a,2),2:shift(a,2)**2-4}
    P=PolynomialRing(ring,'z');z=P.gen();a1=shift(a,1);a2=shift(a,2)
    # g(k)/g(k+2)=(z-a1)(z-a2), g(k+1)/g(k+2)=z-a2.
    assert factor[0]*(z-a1)*(z-a2)+factor[1]*(z-a2)+factor[2]==z*z-4
    Hrecord=read_operator('C')
    H={i:sum(ring(c)*q**e*s**j for b,j,e,c in Hrecord['coefficients'] if b==i)
       for i in range(Hrecord['order']+1)}
    candidate=product(factor,H)
    classical=json.loads((ROOT/'aj/data/six_three_classical_green_73c52db962847de5.json').read_text())
    S=PolynomialRing(QQ,'s');F=S.fraction_field();ss=F.gen()
    at_one=lambda c:sum(F(v)*ss**b for (a,b),v in c.dict().items())
    assert [at_one(factor[i])/at_one(factor[2]) for i in range(3)]==list(map(F,classical['left_multiplier']))
    def encode(c):return [[int(a),int(b),int(v)] for (a,b),v in sorted(c.dict().items())]
    source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result={'schema':'six-three-fixed-H-unboiling-candidate-v1','H_revision':Hrecord['revision'],
            'H_sha256':digest(Hrecord),'source_sha256':source,
            'left_factor':[encode(factor[i]) for i in range(3)],
            'candidate':[encode(candidate[i]) for i in range(7)],'candidate_order':6,
            'coefficient_encoding':'[q exponent,s exponent,integer coefficient]; E*s=q*s*E',
            'exact_E_squared_Zop_squared_minus_four':True,'exact_Newton_kernel_identity':True,
            'classical_monic_factor_matches_Green_certificate':True,
            'quantum_peripheral_membership_proved':False,'actual_C_annihilation_proved':False}
    task=digest({'schema':result['schema'],'source':source,'H':Hrecord})
    Store(DEFAULT_DB).put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_PChat_unboiling_candidate',result),flush=True)
    print('PASS explicit order-six Rraw*H candidate; universal Ore/kernel identities; peripheral certificate pending',flush=True)
    return result


if __name__=='__main__':run()
