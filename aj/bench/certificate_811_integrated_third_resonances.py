"""Exact zero/infinity resonance orders of the actual coupled174 fibers.

This is a rational source-chart audit, never a claim of generic resonance
orders from one actual color or a zero of a separate residual target.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,matrix
from certificate_811_local import OUT


def main():
    start=time.perf_counter();records=[]
    for n in [2,3]:
        stem='actual_integrated_third_coupled_n2' if n==2 else 'actual_integrated_third_source_only_n3'
        data=load(str(OUT/(stem+'.sobj')));M=data['coupled_third_transport174'];K=M.base_ring();R=K.ring();F=R.base_ring();Z=R.gen();q=F(16);dim=M.nrows()
        def at(f,z):
            den=f.denominator()(z)
            if not den:raise ArithmeticError('original resonance source guard fails')
            return F(f.numerator()(z))/den
        def infinity(f):
            if not f:return F(0)
            d=f.numerator().degree()-f.denominator().degree()
            if d>0:raise ArithmeticError('resonance source has unretained positive growth')
            return F(0) if d<0 else F(f.numerator().leading_coefficient()/f.denominator().leading_coefficient())
        A0=M.apply_map(lambda f:at(f,F(0))).change_ring(F);Ai=M.apply_map(infinity).change_ring(F)
        orders={name:[dict(order=j,left_kernel_dimension=int(dim-(q**(j if name=='infinity' else -j)*A-matrix.identity(F,dim)).rank())) for j in range(1,17)] for name,A in [('zero',A0),('infinity',Ai)]}
        eigenvalues={}
        for name,A in [('zero',A0),('infinity',Ai)]:
            factored=A.charpoly().factor();eigenvalues[name]=[dict(factor=str(p),multiplicity=int(m),matching_q_exponents=[j for j in range(-32,33) if p.degree()==1 and p(q**j)==0]) for p,m in factored]
        frame=F(1)/2
        frame_nullity=dim-M.apply_map(lambda f:at(f,frame/q)).change_ring(F).rank() if n==2 else None
        rec=dict(n=n,source_dimension=int(dim),orders=orders,eigenvalues=eigenvalues,actual_n2_frame_flux_kernel_dimension=None if frame_nullity is None else int(frame_nullity))
        records.append(rec);print(json.dumps(rec),flush=True)
    report=dict(status='actual_coupled174_zero_infinity_resonance_orders_audited',prime=1000003,v=4,records=records,actual_fiber_orders_not_generic_budget=True,characteristic_zero=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'actual_integrated_third_resonances.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
