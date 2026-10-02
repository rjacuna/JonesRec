"""Finite exact q-Gosper ansatz for the specialized third-axis remainder."""
import argparse
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,matrix,vector,lcm,save
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--radius',type=int,default=2)
    ap.add_argument('--power',type=int,default=2)
    args=ap.parse_args();start=time.perf_counter()
    r=load(str(OUT/'axis3_fixed_scalar_fiber_v2_N3_p1000003.sobj'))
    M=r['connection'];t=r['remainder'];L=t.base_ring();R=L.ring();F=R.base_ring();X=R.gen()
    v=F(2);N=F(3);D=X**args.power
    for j in range(-args.radius,args.radius+1):
        D*=(X-v**(2*j))**args.power
        D*=(X-v**(2*j)*N**2)**args.power
        D*=(X-v**(2*j)/N**2)**args.power
    degree=int(D.degree());basis=[];columns=[]
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    for component in range(8):
        for exponent in range(degree+1):
            b=vector(L,8);b[component]=L(X**exponent)/D
            basis.append(b);columns.append(b.apply_map(shift)*M-b)
    common=lcm([f.denominator() for row in columns+[t] for f in row])
    polynomials=[[R(f*common) for f in row] for row in columns]
    rhs=[R(f*common) for f in t]
    maxdegree=max([0]+[int(p.degree()) for row in polynomials+[rhs] for p in row if p])
    A=matrix(F,[[row[component][exponent] for row in polynomials]
                 for component in range(8) for exponent in range(maxdegree+1)])
    b=vector(F,[p[exponent] for p in rhs for exponent in range(maxdegree+1)])
    rank=int(A.rank());augmented=int(A.augment(matrix(F,len(b),1,list(b))).rank())
    report=dict(knot='8_11',component='scalar',prime=1000003,parameters=dict(v=2,N=3),
                formal_coordinate='X3',pole_orbit_radius=args.radius,pole_power=args.power,
                flux_numerator_degree=degree,matrix_shape=list(map(int,A.dimensions())),
                rank=rank,augmented_rank=augmented,homogeneous_dimension=A.ncols()-rank,
                consistent=rank==augmented,generic_nonexistence_certified=False,
                characteristic_zero_proved=False,full16_state_flux_found=False,
                boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    if rank==augmented:
        solution=A.solve_right(b);kernel=A.right_kernel().basis()
        flux=sum((c*f for c,f in zip(solution,basis)),vector(L,8))
        if flux.apply_map(shift)*M-flux!=t:raise ArithmeticError('residual rational replay failed')
        save(dict(flux=flux,solution=solution,kernel=kernel,denominator=D,report=report),
             str(OUT/f'axis3_residual_radius{args.radius}_power{args.power}.sobj'))
        report['exact_rational_replay_verified']=True
    (OUT/f'axis3_residual_radius{args.radius}_power{args.power}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
