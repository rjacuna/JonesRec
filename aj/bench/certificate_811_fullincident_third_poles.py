"""Exact block determinant pole catalogue for the full142 third connection."""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,DiGraph,matrix
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');ap.add_argument('--unrestricted-upper',action='store_true');args=ap.parse_args();stem='fullincident_'+args.chart+('_unrestricted' if args.unrestricted_upper else '');start=time.perf_counter();d=load(str(OUT/(stem+'_third_transport_fiber.sobj')));M=d['connection'];L=M.base_ring();R=L.ring();Z=R.gen();F=R.base_ring();v=F(2);N=F(3);dim=M.nrows();edges=[(i,j) for i in range(dim) for j in range(dim) if M[i,j]];g=DiGraph([list(range(dim)),edges],format='vertices_and_edges',loops=True);components=sorted([sorted(c) for c in g.strongly_connected_components()],key=lambda c:c[0]);records=[];roots={}
    for block in components:
        det=M.matrix_from_rows_and_columns(block,block).determinant()
        if not det:raise ArithmeticError('full142 connection determinant block singular')
        numerator=[]
        for p,m in det.numerator().factor():
            key=str(-p[0]/p[1]) if p.degree()==1 else str(p);roots[key]=roots.get(key,0)+int(m);numerator.append(dict(polynomial=list(map(str,p.list())),multiplicity=int(m)))
        records.append(dict(block=block,determinant=det,numerator_factorization=numerator))
    classes=[]
    for z in [N**2/v**2,N**2, v**2*N**2,1/v**4,F(1)/8,F(1)/2]:
        A=M.apply_map(lambda f:f.numerator()(z)/f.denominator()(z)).change_ring(F) if all(f.denominator()(z) for f in M.list()) else None
        classes.append(dict(root=str(z),rank=None if A is None else int(A.rank()),matrix_has_pole=A is None))
    def infinity(f):return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else F(0)
    Ainf=M.apply_map(infinity).change_ring(F);A0=M.apply_map(lambda f:f.numerator()(0)/f.denominator()(0)).change_ring(F)
    spectrum=[dict(order=d,infinity_leading_kernel=int(dim-(v**(2*d)*Ainf-matrix.identity(F,dim)).rank()),zero_leading_kernel=int(dim-(A0/v**(2*d)-matrix.identity(F,dim)).rank())) for d in range(1,9)]
    report=dict(actual_full_source_quotient_dimension=dim,infinity_projection_identity=Ainf*Ainf==Ainf/v**2,zero_projection_identity=A0*A0==v**2*A0,finite_field_spectral_diagnostics=spectrum,exact_block_determinants=len(records),matrix_numerator_zeros=roots,important_local_classes=classes,characteristic_zero=False,only_pole_catalogue_not_completeness_proof=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=F,connection=M,records=records,report=report),str(OUT/(stem+'_third_pole_catalogue_fiber.sobj')));(OUT/(stem+'_third_pole_catalogue_fiber.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
