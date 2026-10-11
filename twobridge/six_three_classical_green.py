"""Fix stored H and solve its classical inverse-Habiro Green certificate.

This is a seed for quantum peripheral unboiling, not a quantum proof.
Multiply the adjoint identity by v-v^-1 before specializing v=q=1.
Its target is (u-u^-1)*sum H_i(s) Z^(4-i), Z=u+u^-1-s-s^-1.
"""
import json,time,hashlib
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,LaurentPolynomialRing,matrix,vector
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export
from fusion_tangle import annular_basis_matrix


def run(max_degree=16,max_left_order=12):
    started=time.time()
    receipt=ROOT/'aj/data/six_three_classical_intertwiner_e73f723f3cb3a27b.json'
    data=json.loads(receipt.read_text())
    P=PolynomialRing(QQ,'s');K=P.fraction_field();s=K.gen()
    R=LaurentPolynomialRing(K,'u');u=R.gen();Z=u+1/u-s-1/s
    C=PolynomialRing(QQ,'z');z=C.gen()
    U=matrix(R,[[sum(R(c)*(u+1/u)**j for j,c in C(p).dict().items())
                 for p in row] for row in data['classical_U']])
    H=[K(p) for p in data['H']]
    den=(u-s)*(1-s*u);diag=(1-s*u)**2+(u-s)**2
    B=diag*matrix.identity(R,7)-den*U
    target=vector(R,[(u-1/u)*den*sum(H[i]*Z**(4-i) for i in range(5))]+[R(0)]*6)
    all_columns=[Z*(u**h-u**-h)*B.column(j) for h in range(1,max_degree+1) for j in range(7)]
    extra=[-target*Z**h for h in range(1,max_left_order+1)]
    support=sorted(set().union(*(set(p.dict()) for col in all_columns+extra+[target] for p in col)))
    flat=lambda col:[col[j][h] for j in range(7) for h in support]
    base_columns=list(map(flat,all_columns));extra_columns=list(map(flat,extra));rhs=flat(target)
    prime=GF(1000003)
    def ev(c):return prime(c.numerator()(2))/prime(c.denominator()(2))
    mod_columns=[[ev(c) for c in col] for col in base_columns]
    mod_extra=[[ev(c) for c in col] for col in extra_columns];mod_rhs=list(map(ev,rhs))
    solution=None
    for left_order in range(max_left_order+1):
        for degree in range(1,max_degree+1):
            cols=base_columns[:7*degree]+extra_columns[:left_order]
            tested=matrix(prime,mod_columns[:7*degree]+mod_extra[:left_order]+[mod_rhs]).transpose()
            # A nonzero (n+1)-minor of [A|b] certifies inconsistency over
            # Q(s), regardless of poles of a putative rational solution.
            if tested.rank()>len(cols):continue
            A=matrix(K,cols).transpose();b=vector(K,rhs)
            print('candidate left order',left_order,'Green support',degree,'system',A.dimensions(),
                  'seconds',round(time.time()-started,2),flush=True)
            try:solution=A.solve_right(b)
            except ValueError:continue
            break
        if solution is not None:break
    if solution is not None:
        specs=[(j,h) for h in range(1,degree+1) for j in range(7)]
        ordinary=vector(R,7)
        for c,(j,h) in zip(solution[:7*degree],specs):ordinary[j]+=c*(u**h-u**-h)
        multiplier=[K(0)]*left_order+[K(1)]
        for h,c in enumerate(solution[7*degree:],1):multiplier[left_order-h]=c
        factor=sum(c*Z**(left_order-i) for i,c in enumerate(multiplier))
        assert B*(Z*ordinary)==factor*target
        colored=annular_basis_matrix(7,R).inverse()*ordinary
        source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
        result={'schema':'six-three-classical-fixed-H-Green-v1','H_revision':data['H_revision'],
                'source_sha256':source,'input_sha256':hashlib.sha256(receipt.read_bytes()).hexdigest(),
                'degree':degree,'ordinary_R':list(map(str,ordinary)),
                'left_multiplier_order':left_order,'left_multiplier':list(map(str,multiplier)),
                'colored_R':list(map(str,colored)),'identity_verified':True,
                'quantum_certificate':False,'actual_C_annihilation_proved':False,
                'elapsed_seconds':time.time()-started}
        task=digest({'schema':result['schema'],'source':source,'input':result['input_sha256'],
                     'degree':degree,'left_order':left_order})
        Store(DEFAULT_DB).put(task,'result',0,result)
        print('SAVED',immutable_export('six_three_classical_green',result),flush=True)
        return result
    print('BOUNDED classical Green ansatz exhausted; no nonexistence conclusion',flush=True)


if __name__=='__main__':run()
