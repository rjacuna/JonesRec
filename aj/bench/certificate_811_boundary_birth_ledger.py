"""Actual-source first-axis lower-face and color-created shell ledger.

This independent finite-field replay retains raw Ahat, all source states and
boundary13's regular/double-zero flux. A nonzero quotient target is allowed;
only the assembled quotient minus lower flux plus birth shell must vanish.
Finite colors are diagnostics, never an AnnAll proof.
"""
import argparse,hashlib,json,sys,time
from functools import lru_cache
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_network import evaluator
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_component4_firstaxis import reduce_top_axis
from certificate_811_fullincident_firstaxis import reduce_upper

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',nargs='+',type=int,default=[2,3]);ap.add_argument('--prime',type=int,default=1000003);ap.add_argument('--v',type=int,default=4);args=ap.parse_args();start=time.perf_counter();F=GF(args.prime);v=F(args.v);network=load(str(OUT/'network_flat_state.sobj'));rawpath=ROOT/'out/qholo/8_11_ahat.json';raw=json.loads(rawpath.read_text())['coefficients'];order=max(r[0] for r in raw);inc=[0,4,8,12];actual,Z,top=evaluator(v,include_channels=True);q=v**(-2);qe={e:q**e for b,j,e,c in raw};reports=[];portable=[]
    qi=lambda m:(v**m-v**(-m))/(v-1/v)
    @lru_cache(None)
    def fac(m):return prod((qi(j) for j in range(1,m+1)),start=F(1))
    def h(n,k):return F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    def scale(n):return v**(-2*n*(n+2))/qi(n+1)
    def state(n,k1,k2,k3):
        values=vector(F,[1])
        for alpha,ks in [(2,(k1,)),(-1,(k1,k2)),(2,(k2,k3)),(-3,(k3,))]:values=vector(F,[a*b for a in values for b in [Z(alpha,n,ks),top(alpha,n,ks)]])
        return scale(n)*h(n,k1)*h(n,k2)*h(n,k3)*values
    def summand(n,k1,k2,k3):return scale(n)*h(n,k1)*h(n,k2)*h(n,k3)*Z(2,n,(k1,))*Z(-1,n,(k1,k2))*Z(2,n,(k2,k3))*Z(-3,n,(k3,))
    for n in args.colors:
        N=v**n;B=PolynomialRing(F,'X2');K=B.fraction_field();Y=K(B.gen());R=PolynomialRing(K,'X1');X=R.gen();L=R.fraction_field();p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
        def embed(f,offset=0):
            def pol(a):
                out=R(0)
                for (a,b,c,d,e),z in a.dict().items():
                    if c%2 or d%2 or e:raise ArithmeticError('incident source shape mismatch')
                    out+=F(z)*v**(a+offset*b)*N**b*X**(c//2)*Y**(d//2)
                return out
            return L(pol(f.numerator()))/pol(f.denominator())
        def evalf(f,x,y):
            def pol(a):return sum((c.numerator()(y)/c.denominator()(y)*x**i for i,c in enumerate(a.list())),F(0))
            denominator=pol(f.denominator())
            if not denominator:raise ArithmeticError('source flux evaluation guard failed')
            return F(pol(f.numerator())/denominator)
        def entry(f,n0,ks):
            xs=[v,v**n0]+[v**k for k in ks];den=f.denominator().change_ring(F)(*xs)
            if not den:raise ArithmeticError('actual color transport denominator zero')
            return F(f.numerator().change_ring(F)(*xs))/den
        M=matrix(L,4,4,lambda i,j:embed(network['scalar_index_ratios'][0]*network['transports'][0][inc[i],inc[j]]));basis=list(map(L,[1,1/(X-p),1,X,1/(X-p),1,1/(X-p),1/(X-s),1,X,1/(X-p),1/(X-s),1/(X-s)**2]));states=[0,0,4,4,4,8,8,8,12,12,12,12,12];prefix=matrix.identity(L,4);fr=L(1);records=[]
        Qj={j:(q**n)**j for b,j,e,c in raw};coefficients=[F(0)]*(order+1)
        for b,j,e,c in raw:coefficients[b]+=F(c)*qe[e]*Qj[j]
        for r in range(order+1):
            if r:
                fr*=L(v**(2*r)*N**2-X)/(v**(2*r+2)*N**2*X-1);C=matrix(L,4,4,lambda i,j:embed(network['transports'][3][inc[i],inc[j]]/network['transports'][3][0,0],r-1));prefix=C*prefix
            original=fr*prefix.row(0);flux=vector(L,4);coeff=[]
            def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
            for i in range(4):
                forced=original[i]-sum((shift(flux[j])*M[j,i] for j in range(i)),L(0))
                if i==0:rec=reduce_first_axis(forced,M[i,i],v,N,Y,r+1)
                elif i==1:rec=reduce_top_axis(forced,M[i,i],v,N,r+1)
                else:rec=reduce_upper(forced,M[i,i],v,N,Y,r+1,keep_self=True,retain_linear=i==3,double_zero=i==3)
                flux[i]=rec['flux'];coeff+=list(rec['remainder'])
            remainder=vector(L,4)
            for c,b,st in zip(coeff,basis,states):remainder[inc.index(st)]+=c*b
            if flux.apply_map(shift)*M-flux+remainder!=original:raise ArithmeticError('first-axis original row replay failed')
            upper=[flux[i]/L((X-x0)**(2 if i==3 else 1)) for i in range(4)]
            if any(not f.denominator()(x0) for f in upper):raise ArithmeticError('upper factor regularity failed')
            quotient_sum=F(0);lower_sum=F(0);old_sum=F(0);birth=[F(0)]*3
            for k2 in range(n+1):
                for k3 in range(n+1):
                    tail=matrix.identity(F,4)
                    for d in range(r):
                        A=network['vertex_transports'][2][-1].apply_map(lambda f:entry(f,n+d,[0,k2,k3])).change_ring(F);C=network['vertex_transports'][3][-1].apply_map(lambda f:entry(f,n+d,[0,k2,k3])).change_ring(F);tail=A.tensor_product(C)*tail
                    gamma=N**(-4*r)*v**(-2*r*r)*(v**2*N**2-1)/(v**(2*r+2)*N**2-1);outside=gamma
                    for k in [k2,k3]:
                        outside*=prod(((v**(2*i)*N**2-v**(2*k))/(v**(2*i+2)*N**2*v**(2*k)-1) for i in range(1,r+1)),start=F(1))
                    low=state(n,0,k2,k3);y=v**(2*k2)
                    lower_sum+=outside*sum((evalf(flux[i],F(1),y)*tail[0,t]*low[inc[i]+t] for i in range(4) for t in range(4)),F(0))
                    for k1 in range(n+1):
                        ss=state(n,k1,k2,k3);x=v**(2*k1)
                        quotient_sum+=outside*sum((evalf(remainder[i],x,y)*tail[0,t]*ss[inc[i]+t] for i in range(4) for t in range(4)),F(0));old_sum+=summand(n+r,k1,k2,k3)
            for k1 in range(n+r+1):
                for k2 in range(n+r+1):
                    for k3 in range(n+r+1):
                        face=0 if k1>n else 1 if k2>n else 2 if k3>n else None
                        if face is not None:birth[face]+=summand(n+r,k1,k2,k3)
            if quotient_sum-lower_sum!=old_sum:raise ArithmeticError('actual oldbox quotient/lowerflux assembly mismatch')
            if old_sum+sum(birth,F(0))!=actual(n+r):raise ArithmeticError('disjoint actual birthshell/source mismatch')
            rec=dict(offset=r,raw_coefficient=int(coefficients[r]),oldbox=int(old_sum),quotient=int(quotient_sum),lower_k1_flux=int(lower_sum),birth_first_exceed=[int(a) for a in birth],actual_color_value=int(actual(n+r)),actual_oldbox_assembly_passed=True,actual_disjoint_shell_assembly_passed=True)
            records.append(rec);portable.append(dict(n=n,offset=r,original_incident_row=original,incident_flux=flux,remainder=remainder,upper_regular_factors=upper));print(json.dumps(dict(phase='actual_boundary_birth_color',n=n,offset=r,seconds=time.perf_counter()-start)),flush=True)
        quotient_target=sum((F(rec['raw_coefficient'])*rec['quotient'] for rec in records),F(0));lower_target=sum((F(rec['raw_coefficient'])*rec['lower_k1_flux'] for rec in records),F(0));birth_targets=[sum((F(rec['raw_coefficient'])*rec['birth_first_exceed'][i] for rec in records),F(0)) for i in range(3)];assembled=quotient_target-lower_target+sum(birth_targets,F(0))
        if assembled:raise ArithmeticError('actual full raw target boundary/shell assembly is nonzero')
        reports.append(dict(n=n,rows=records,quotient_target=int(quotient_target),lower_flux_target=int(lower_target),birth_target_first_exceed=[int(a) for a in birth_targets],assembled_residual=int(assembled),quotient_target_not_assumed_zero=True))
    report=dict(source='actual braid-defined 8_11 finite channel source',operator_sha256=hashlib.sha256(rawpath.read_bytes()).hexdigest(),raw_operator_rows=len(raw),raw_content_division_used=False,prime=args.prime,v=args.v,colors=reports,lower_flux_not_discarded=True,actual_upper_face_doublezero_replayed=True,disjoint_created_shells_retained=True,finite_field_diagnostic_only=True,characteristic_zero_kernel_assembly=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(report=report,original_flux_rows=portable),str(OUT/'actual_boundary_birth_ledger.sobj'));(OUT/'actual_boundary_birth_ledger.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='colors'}),flush=True)
if __name__=='__main__':main()
