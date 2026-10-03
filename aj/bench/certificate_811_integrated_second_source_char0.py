"""Bounded exact characteristic-zero source-chart constraints for integrated44.

The immutable actual first color/index matrices are embedded over QQ(v,N,X3)
with formal X2. No raw target, specialization inference, or independence
premise is introduced. The default stage handles one44-by44 constraint.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix
from certificate_811_local import OUT
from certificate_811_integrated_second_source_chart import SourceChart


class GenericSourceChart(SourceChart):
    def __init__(self,first):
        self.n=None;self.F=QQ;self.P=PolynomialRing(QQ,['v','N','X3']);self.K=self.P.fraction_field()
        self.v,self.N,self.Z=map(self.K,self.P.gens());self.q=self.v**2
        self.R=PolynomialRing(self.K,'X2');self.Y=self.R.gen();self.L=self.R.fraction_field();self.dim=44
        self.p=1/(self.v**4*self.N**2);self.s=1/self.q;self.x0=self.q*self.N**2
        keep=list(range(40))+list(range(48,52))
        self.original_transports={1:first['reduced_transports'][1].matrix_from_rows_and_columns(keep,keep).apply_map(self.embed).change_ring(self.L)}
        self.M=self.original_transports[1]
    def embed(self,f):
        def pol(p):
            out=self.R(0)
            for (a,b,c,d),co in p.dict().items():out+=QQ(co)*self.v**a*self.N**b*self.Y**c*self.Z**d
            return out
        return self.L(pol(f.numerator()))/pol(f.denominator())


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--stage',choices=['zero','self','linear','chart'],default='zero');args=ap.parse_args();start=time.perf_counter()
    path=OUT/'actual_integrated_affine56_constraint.sobj';first=load(str(path));chart=GenericSourceChart(first);K=chart.K;M=chart.M;dim=44
    print(json.dumps(dict(phase='actual_second_char0_source44_loaded',stage=args.stage,seconds=time.perf_counter()-start)),flush=True)
    if args.stage=='chart':
        chart.build()
        factors=sorted({p for f in chart.projection.list() if f for p,m in f.denominator().factor()},key=str)
        profiles=[dict(factor=str(p),degrees=list(map(int,[p.degree(g) for g in chart.P.gens()])),terms=len(p.dict())) for p in factors]
        report=dict(status='actual_second_full_source_chart_char0_replayed',source_dimension=44,ambient_classes=176,exact_relation_rank=len(chart.rowpiv),quotient_dimension=len(chart.keep),kernel_dimensions=chart.kernel_dimensions,exact_original_coordinate_replays=176*44,explicit_two_sided_inverse_and_full_generator_coverage=True,original_source_artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),coefficient_field='QQ(v,N,X3)',formal_integrated_index='X2',projection_denominator_factors=profiles,unused_self_rank_witness_not_used_in_projection=True,original_source_preproduct_guards_retained_in_reference=True,characteristic_zero=True,natural_guard_proofs_complete=False,raw_target_reduction_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        artifact=dict(field=K,original_second_connection44=M,relation_matrix=chart.H,flux_generators=chart.flux_generators,projection=chart.projection,quotient_flux_corrections=chart.corrections,ambient_physical44_basis=chart.ambient,retained_physical44_basis=chart.B,retained_indices=chart.keep,kernel_dimensions=chart.kernel_dimensions,report=report)
        stem='actual_integrated_second_source_char0_chart';save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
        return
    if args.stage=='zero':A=M.apply_map(lambda f:chart.at(f,0)).change_ring(K)/chart.q-matrix.identity(K,dim)
    elif args.stage=='self':A=M.apply_map(lambda f:chart.at(f,chart.s/chart.q)).change_ring(K)
    else:A=chart.q*M.apply_map(chart.infinity).change_ring(K)-matrix.identity(K,dim)
    print(json.dumps(dict(phase='actual_second_char0_constraint44_created',stage=args.stage,nonzero_entries=sum(bool(f) for f in A.list()),seconds=time.perf_counter()-start)),flush=True)
    basis=A.left_kernel().basis_matrix()
    if any((basis*A).list()):raise ArithmeticError('characteristic-zero original source kernel identities fail')
    rows=list(A.transpose().pivots());cols=list(A.pivots());pivot=A.matrix_from_rows_and_columns(rows,cols);inverse=pivot.inverse()
    if inverse*pivot!=matrix.identity(K,len(rows)) or pivot*inverse!=matrix.identity(K,len(rows)):
        raise ArithmeticError('characteristic-zero source pivot two-sided inverse fails')
    if A.matrix_from_columns(cols)*inverse*A.matrix_from_rows(rows)!=A:
        raise ArithmeticError('characteristic-zero original source full pivot coverage fails')
    denominator_factors=sorted({str(p) for B in [A,basis,inverse] for f in B.list() if f for p,m in f.denominator().factor()})
    report=dict(status='actual_second_source_char0_constraint_replayed',stage=args.stage,source_dimension=44,kernel_dimension=basis.nrows(),exact_constraint_rank=len(rows),exact_original_kernel_coordinate_replays=basis.nrows()*44,explicit_two_sided_inverse_and_full_generator_coverage=True,original_source_artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),coefficient_field='QQ(v,N,X3)',formal_integrated_index='X2',original_source_preproduct_guards_retained_in_reference=True,added_denominator_factors=denominator_factors,characteristic_zero=True,natural_guard_proofs_complete=False,full_source_chart_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,original_second_connection44=M,constraint=A,basis=basis,pivot_rows=rows,pivot_columns=cols,pivot=pivot,pivot_inverse=inverse,report=report)
    stem='actual_integrated_second_source_char0_'+args.stage;save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
