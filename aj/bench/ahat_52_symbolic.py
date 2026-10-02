"""Replay fixed 5_2 Ahat algebra from the compact double sum.

This does NOT identify that sum with the formal plat Jones sequence.
The Gaussian component law is independently proved in TwistInner.lean.
The result records interior algebra and bottom flux, not an AnnAll theorem.
"""
import os,sys,json,time,hashlib
sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from sage.all import QQ,PolynomialRing,lcm,save
from multitelescoping import Problem
from state_telescoping import StateProblem
from pretty import load


def setup():
    B=PolynomialRing(QQ,names=('q','Q'));q,Q=B.gens();K=B.fraction_field()
    R=PolynomialRing(K,'V');V=R.gen();L=R.fraction_field()
    def sn(f):
        f=L(f)
        def p(p): return R({e:K(c.numerator()(q,q*Q))/K(c.denominator()(q,q*Q)) for e,c in p.dict().items()})
        return L(p(f.numerator()))/p(f.denominator())
    def sk(f):
        f=L(f);return L(f.numerator()(q*V))/f.denominator()(q*V)
    p=Problem(R,(1-q**2*Q*V)/(1-q**2*Q)*(1-1/(q*Q))/(1-V/(q*Q)),
              [q*(1-q**2*Q*V)*(1-V/Q)],sn,[sk])
    # State [S(k),S(k+1)] with S(k)=sum_j q^(j(j+1)) Gaussian(k,j).
    alpha=1+q-q**2*V+q**4*V**2;beta=-q+q**2*V
    state=StateProblem(p,[[0,1],[beta,alpha]])
    u,_=load('5_2','A');order=max(b for b,j,e in u)
    a=[K(sum(c*q**e*Q**j for (b,j,e),c in u.items() if b==i)) for i in range(order+1)]
    return state,a,u


def run():
    state,a,u=setup();q,Q=state.K.ring().gens();V=state.R.gen()
    rel,_=state.p.relative(len(a)-1)
    D=V**2*lcm([x.denominator() for x in rel])
    start=time.perf_counter();result=state.search_fixed(a,5,[D,D])
    if result is None: raise ArithmeticError('fixed certificate not recovered')
    b0,b1=result['flux'];bottom=b0(1)+b1(1)*(1+q**2)
    if bottom: raise ArithmeticError('nonzero bottom flux')
    report=dict(knot='5_2',kind='A',index='F(n)=J(n+1); Q=q^n',order=len(a)-1,
                operator_terms=len(u),seconds=time.perf_counter()-start,
                matrix_shape=list(map(int,result['matrix_shape'])),interior_verified=True,
                lower_flux_zero=True,upper_support_argument='g(n+4,n+5)=0; denominators regular',
                source_identification_proved=False,lean_ann_all_proved=False,
                operator_sha256=hashlib.sha256(json.dumps(sorted((list(k),int(v)) for k,v in u.items())).encode()).hexdigest())
    root=os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))),'out','holonomic_source')
    os.makedirs(root,exist_ok=True)
    save(result,os.path.join(root,'5_2_A_fixed_state_certificate.sobj'))
    with open(os.path.join(root,'5_2_A_fixed_state_report.json'),'w') as f: json.dump(report,f,indent=2)
    print(json.dumps(report,indent=2))
    return state,result

def emit_lean(state,result):
    """Export two state coordinates and the lower endpoint to kernel algebra.

    These are algebra theorems; they do not erase the source-identification
    or finite-support obligations of the actual knot annihilation theorem.
    """
    from rational_identity import flatten_terms,lean_identity
    b0,b1=result['flux'];target,rho=state.target(result['coefficients'])
    sk=state.p.sk[0];q,Q=state.K.ring().gens()
    identities=[]
    for i in range(2):
        identities.append(('A52State'+str(i),[state.L(target[i])]+
            [-rho*sk(b)*state.M[j,i] for j,b in enumerate([b0,b1])]+
            [state.L(result['flux'][i])]))
    identities.append(('A52Lower',[state.L(b0(1)),state.L(b1(1)*(1+q**2))]))
    root=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    for name,terms in identities:
        code=lean_identity(flatten_terms(terms),name)
        code=code.replace('set_option maxHeartbeats 0',
                          'set_option maxHeartbeats 0\nset_option linter.unusedVariables false')
        path=os.path.join(root,'lean','JonesRec','Ore','Check','Ann',name+'.lean')
        with open(path,'w') as f: f.write(code)
        print(path,flush=True)

if __name__=='__main__':
    state,result=run()
    if '--emit-lean' in sys.argv: emit_lean(state,result)
