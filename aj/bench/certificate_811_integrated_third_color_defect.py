"""Actual coupled-source compatibility of color and the third index.

The defect kills the actual source only for k3<n. Any terminal readback is
reported separately and cannot authorize elimination at k3=n by itself.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=2);args=ap.parse_args();start=time.perf_counter()
    color=load(str(OUT/('actual_integrated_third_color_n'+str(args.n)+'.sobj')))
    if args.n!=2:raise ValueError('old third transport readback currently specializes actualn2 only')
    index=load(str(OUT/'actual_integrated_third_coupled_n2.sobj'))
    nextindex=load(str(OUT/('actual_integrated_third_source_only_n'+str(args.n+1)+'.sobj')))
    C=color['coupled_color_transport174'];M=index['coupled_third_transport174'];Mn=nextindex['coupled_third_transport174']
    K=C.base_ring();R=K.ring();F=R.base_ring();Z=R.gen();v=F(4);q=v**2;n=args.n
    def shift(f):return K(f.numerator()(q*Z))/f.denominator()(q*Z)
    # All operands keep their actual endpoint/source provenance. Sparse
    # multiplication avoids expanding products known to be literal zero.
    def product(A,B):
        out=matrix(K,A.nrows(),B.ncols());br=[[(j,b) for j,b in enumerate(row) if b] for row in B.rows()]
        for i,row in enumerate(A.rows()):
            for k,a in enumerate(row):
                if not a:continue
                for j,b in br[k]:out[i,j]+=a*b
        return out
    H=product(Mn,C)-product(C.apply_map(shift),M)
    positions=[(i,j) for i in range(174) for j in range(174) if H[i,j]]
    save(dict(defect=H,original_color174=C,original_third174=M,new_color_third174=Mn,
              actual_old_states=color['actual_old_states'],strict_source_scope='k3<n',endpoint_extension_not_proved=True),
         str(OUT/('actual_integrated_third_color_defect_n'+str(n)+'_prefix.sobj')))
    def at(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('source compatibility original lattice guard fails')
        return F(f.numerator()(z))/den
    checks=[];endpoint=None
    for r in color['actual_old_states']:
        k3=r['k3'];z=v**(2*k3)
        try:values=H.apply_map(lambda f:at(f,z)).change_ring(F)*r['state174']
        except ArithmeticError:
            if k3<n:raise
            endpoint=dict(k3=k3,guarded=False,extension_not_inferred=True);continue
        if k3<n:
            if any(values):raise ArithmeticError('original coupled color/third source compatibility fails')
            checks.append(dict(k3=k3,actual174_defect_zero=True))
        else:endpoint=dict(k3=k3,guarded=True,actual_nonzero_rows=[i for i,x in enumerate(values) if x],extension_not_inferred=True)
    # First report an exact field rank only when original defect is nonzero.
    rank=H.rank() if positions else 0
    report=dict(status='actual_coupled174_color_third_compatibility_replayed',n=n,v=int(v),N=int(v**n),prime=int(F.characteristic()),source_dimension=174,nonzero_defect_entries=len(positions),exact_rational_defect_rank=int(rank),actual_strict_source_checks=len(checks),endpoint_diagnostic=endpoint,source_relation_scope='k3<n; terminal extension requires a separate actual source argument',all_original_color_creation_and_finite_faces_retained=True,no_source_independence_or_target_zero_required=True,characteristic_zero=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(defect=H,original_color174=C,original_third174=M,new_color_third174=Mn,actual_old_states=color['actual_old_states'],source_checks=checks,report=report)
    stem='actual_integrated_third_color_defect_n'+str(n);save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
