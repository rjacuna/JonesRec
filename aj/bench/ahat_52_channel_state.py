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


def replay(s,max_color=5):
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
    index_checks=0;color_checks=0
    for n in range(max_color+1):
        for k in range(n+3):
            M=s.M.apply_map(lambda f:entry(f,n,k)).change_ring(QQ)
            assert M*state(n,k)==state(n,k+1),('index state mismatch',n,k)
            index_checks+=1
            if k<=n:
                A=s.A.apply_map(lambda f:entry(f,n,k)).change_ring(QQ)
                assert A*state(n,k)==state(n+1,k),('color state mismatch',n,k)
                color_checks+=1
    print(dict(index_state_checks=index_checks,color_state_checks=color_checks,
               color_checks_require_k_le_n=True,all_index_color_law_proved=False),flush=True)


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
    if '--replay' in sys.argv: replay(s)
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
        start=time.perf_counter()
        result=s.search_fixed(a,degree,[denominator]*s.d)
        print(dict(degree=degree,interior_identity_found=result is not None,
                   boundaries_certified=False,source_color_law_proved=False,
                   seconds=time.perf_counter()-start),flush=True)
        if result:
            assert s.verify(a,result['flux'])
            out=ROOT/'out'/'holonomic_source';out.mkdir(parents=True,exist_ok=True)
            path=out/f'5_2_A_twisted_channel_state_degree{degree}.sobj'
            save(result,str(path))
            print(dict(saved=str(path),matrix_shape=list(map(int,result['matrix_shape']))),flush=True)
