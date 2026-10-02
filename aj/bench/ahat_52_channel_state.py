"""Fixed 5_2 Ahat discovery on the combined twisted-channel state.

The index laws are proved in TwistedChannel.lean. The boundary color ratio
is interior only: its singular support transitions need a separate proof.
Nothing here claims actual Jones AnnAll or even all-index color-state validity.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import QQ, PolynomialRing, matrix, lcm, save
from multitelescoping import Problem
from color_state_telescoping import ColorStateProblem
from pretty import load


def setup(defect=False):
    T=PolynomialRing(QQ,names=('v','N','V')); L=T.fraction_field()
    v,N,V=map(L,T.gens()); qi=lambda x:(x-1/x)/(v-1/v)
    def state(positive):
        a0=v*(N**2-V**2)*(v**2*V**2-1)*(v**4*N**2*V**2-1) if positive else \
           v**3*(N**2-V**2)*(v**4*N**2*V**2-1)
        a1=-(v**2-1)**2*(v**6*N**2*V**4-v**4*N**4*V**2+v**4*N**2*V**4-
             v**2*N**2*V**2+N**2-V**2) if positive else \
           -V**2*(v**2-1)**2*(-v**6*N**4*V**2+v**6*N**2*V**4+v**2*N**2-v**2*V**2+N**2)
        a2=-v*N**2*(V**2 if positive else V**4)*(v**2-1)**4
        rk=qi(v**2*N*V)*qi(v*N/V)
        D=v*N
        weight=v**4*D**4 if positive else -v**(-6)*D**(-6)
        rn=weight*qi(v**3*D**2)*qi(v*D*V)/(qi(v*D**2)*qi(v*D/V))
        Mk=matrix(L,[[0,1,0],[-a0/a2,-a1/a2,0],[0,0,rk]])
        Mn=matrix(L,[[1,0,1],[0,1,rk],[0,0,rn]])
        return Mk,Mn
    Ck,Cn=state(False); Ek,En=state(True)
    if defect:
        for label,Mk,Mn in [('c',Ck,Cn),('e',Ek,En)]:
            H=Mk.apply_map(lambda f:f(v,v*N,V))*Mn-Mn.apply_map(lambda f:f(v,N,v*V))*Mk
            print(label,'compatibility defect rank',H.rank(),flush=True)
            for row in H.rows():
                if any(row):
                    print('constraint',[x.factor() for x in row],flush=True)
                    break
        return
    def reduce_state(Mk,Mn):
        H=Mk.apply_map(lambda f:f(v,v*N,V))*Mn-Mn.apply_map(lambda f:f(v,N,v*V))*Mk
        assert H.rank()==1
        row=next(row for row in H.rows() if any(row))
        assert row[2]
        boundary=[-row[0]/row[2],-row[1]/row[2]]
        reduced_k=matrix(L,[list(Mk.row(0)[:2]),list(Mk.row(1)[:2])])
        reduced_n=matrix(L,[[Mn[i,j]+Mn[i,2]*boundary[j] for j in range(2)] for i in range(2)])
        # This is an algebraically inferred source relation. It is NOT yet
        # a proof that the boundary coordinate can be eliminated everywhere.
        return reduced_k,reduced_n
    Ck,Cn=reduce_state(Ck,Cn); Ek,En=reduce_state(Ek,En)
    Mk=Ck.tensor_product(Ek); Mn=Cn.tensor_product(En)
    rn=N**(-4)*v**(-6)*qi(v*N/V)*qi(v*N)/(qi(v**2*N*V)*qi(v**2*N))
    rk=-1/(qi(v*V)**2*qi(N/V)*qi(v**2*N*V))
    B=PolynomialRing(QQ,names=('v','N')); K=B.fraction_field()
    R=PolynomialRing(K,'V'); F=R.fraction_field()
    def nest(f):
        f=L(f)
        def poly(p):
            return sum((K(c*B.gen(0)**e[0]*B.gen(1)**e[1])*R.gen()**e[2]
                        for e,c in p.dict().items()),R(0))
        return F(poly(f.numerator()))/poly(f.denominator())
    v,N=B.gens()
    def sn(f):
        f=F(f)
        def poly(p): return R({e:K(c.numerator()(v,v*N))/c.denominator()(v,v*N)
                              for e,c in p.dict().items()})
        return F(poly(f.numerator()))/poly(f.denominator())
    def sk(f):
        f=F(f); V=R.gen()
        return F(f.numerator()(v*V))/f.denominator()(v*V)
    p=Problem(R,nest(rn),[nest(rk)],sn,[sk])
    s=ColorStateProblem(p,Mk.apply_map(nest),Mn.apply_map(nest))
    u,_=load('5_2','A')
    a=[K(sum(c*v**(-2*e)*N**(-2*j) for (b,j,e),c in u.items() if b==i))
       for i in range(max(b for b,j,e in u)+1)]
    return s,a


def replay(s,a,max_color=5):
    """Independent finite-sum state checks; the outer singular edge is excluded."""
    from functools import lru_cache
    from math import prod
    from sage.all import vector
    v=QQ(2); qi=lambda m:(v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fact(m): return prod((qi(j) for j in range(1,m+1)),start=QQ(1))
    @lru_cache(None)
    def Z(positive,n,k):
        return sum(((v**(2*j*(j+1)) if positive else (-1)**j*v**(-3*j*(j+1)))*
                    qi(2*j+1)*fact(j+k)/fact(j-k) for j in range(k,n+1)),QQ(0))
    def state(n,k):
        return vector(QQ,[Z(False,n,k+i)*Z(True,n,k+j) for i in range(2) for j in range(2)])
    def coeff(c,n):
        c=s.K(c)
        return QQ(c.numerator()(v,v**n))/c.denominator()(v,v**n)
    def entry(f,n,k):
        f=s.L(f)
        def poly(p): return sum((coeff(c,n)*(v**k)**int(e) for e,c in p.dict().items()),QQ(0))
        return poly(f.numerator())/poly(f.denominator())
    def scalar(n,k):
        return (-1)**k*v**(-2*n*(n+2))*fact(n-k)/(qi(n+1)*fact(k)**2*fact(n+k+1))
    index_checks=0;color_checks=0
    target_checks=0;backward_target_checks=0;singular_backward_cells=0
    target,_=s.target(a)
    order=len(a)-1
    top=s.backward_reference(order)
    top_target,_=top.target(a)
    for n in range(max_color+1):
        for k in range(n+3):
            M=s.M.apply_map(lambda f:entry(f,n,k)).change_ring(QQ)
            assert M*state(n,k)==state(n,k+1),('index state mismatch',n,k)
            index_checks+=1
            if k<=n:
                A=s.A.apply_map(lambda f:entry(f,n,k)).change_ring(QQ)
                assert A*state(n,k)==state(n+1,k),('color state mismatch',n,k)
                color_checks+=1
                actual=sum((coeff(c,n)*scalar(n+i,k)*state(n+i,k)[0]
                            for i,c in enumerate(a)),QQ(0))
                composed=scalar(n,k)*vector(QQ,[entry(f,n,k) for f in target])*state(n,k)
                assert actual==composed,('shifted operator target mismatch',n,k)
                target_checks+=1
        for k in range(n+order+2):
            actual=sum((coeff(c,n)*scalar(n+i,k)*state(n+i,k)[0]
                        for i,c in enumerate(a) if k<=n+i),QQ(0))
            try:
                composed=(scalar(n+order,k)*vector(QQ,[entry(f,n,k) for f in top_target])*
                          state(n+order,k)) if k<=n+order else QQ(0)
            except ZeroDivisionError:
                # Backward channel transitions are globally regular, but
                # the scalar normalization still has moving factorial poles.
                singular_backward_cells+=1
                continue
            assert actual==composed,('backward operator target mismatch',n,k)
            backward_target_checks+=1
    print(dict(index_state_checks=index_checks,color_state_checks=color_checks,
               shifted_operator_target_checks=target_checks,
               backward_target_checks=backward_target_checks,
               singular_backward_target_cells=singular_backward_cells,
               color_checks_require_k_le_n=True,all_index_color_law_proved=False),flush=True)


def actual_window_replay(max_n=3):
    """Check stored-operator/index conventions on the independent braid AST."""
    from knot_sum import Compiler,evaluate
    root=Compiler().compile([2,2,-1,-1,2],4,collapse_runs=True,simplify_support=True)
    u,_=load('5_2','A'); order=max(b for b,j,e in u)
    A=QQ(2); q=A**(-4)
    values=[evaluate(root,n,A) for n in range(max_n+order+1)]
    for n in range(max_n+1):
        residual=sum((c*q**(e+j*n)*values[n+b] for (b,j,e),c in u.items()),QQ(0))
        assert residual==0,('actual stored Ahat window mismatch',n)
    print(dict(actual_braid_operator_windows=max_n+1,
               index='F(n)=J(n+1), Q=q^n',all_index_annihilation_proved=False),flush=True)


if __name__=='__main__':
    import time
    if '--defect' in sys.argv:
        setup(True);sys.exit(0)
    start=time.perf_counter(); s,a=setup(); target,rho=s.target(a)
    D=lcm([x.denominator() for x in target])
    if '--det-poles' in sys.argv:
        v=s.K.ring().gen(0); V=s.R.gen()
        det=(rho*s.M).det()
        back=s.R(det.numerator()(V/v))
        D=lcm(D,back)
    print(dict(state_dimension=s.d,order=len(a)-1,compatibility_verified=True,
               target_nonzero_coordinates=[i for i,x in enumerate(target) if x],
               target_denominator_degree=int(D.degree()),
               seconds=time.perf_counter()-start),flush=True)
    if '--replay' in sys.argv: replay(s,a)
    if '--actual-windows' in sys.argv: actual_window_replay()
    if '--probe' in sys.argv:
        degree=int(sys.argv[sys.argv.index('--probe')+1]);start=time.perf_counter()
        power=int(sys.argv[sys.argv.index('--pole-power')+1]) if '--pole-power' in sys.argv else 2
        result=s.probe_fixed(a,degree,dict(v=2,N=3),1000003,[s.R.gen()**power*D]*s.d)
        result['extra_V_pole_power']=power
        result['determinant_poles']='--det-poles' in sys.argv
        result['seconds']=time.perf_counter()-start
        print(result,flush=True)
    if '--search' in sys.argv:
        degree=int(sys.argv[sys.argv.index('--search')+1])
        denominator=s.R.gen()**2*D
        step=2 if '--even' in sys.argv else 1
        if step==2:
            V=s.R.gen()
            assert all(f(-V)==f for f in list(target)+list(s.M.list())+[rho])
            assert denominator(-V)==denominator
        start=time.perf_counter()
        solver='singular' if '--singular' in sys.argv else 'sage'
        result=s.search_fixed(a,degree,[denominator]*s.d,monomial_step=step,linear_solver=solver)
        print(dict(degree=degree,monomial_step=step,interior_identity_found=result is not None,
                   linear_solver=solver,
                   boundaries_certified=False,source_color_law_proved=False,
                   seconds=time.perf_counter()-start),flush=True)
        if result:
            assert s.verify(a,result['flux'])
            out=ROOT/'out'/'holonomic_source';out.mkdir(parents=True,exist_ok=True)
            path=out/f'5_2_A_twisted_channel_state_degree{degree}.sobj'
            save(result,str(path))
            print(dict(saved=str(path),matrix_shape=list(map(int,result['matrix_shape']))),flush=True)
