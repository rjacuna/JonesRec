"""Audit the omitted X3=1 parent-flux orbit without evaluating flux at zero.

Retains rational source rows. A pole-class exclusion is relative to this
finite chart, not a completeness theorem or a source-bound AnnAll proof.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector,lcm
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--chart',choices=['regular12','boundary13'],default='regular12');ap.add_argument('--chain-length',type=int,default=3);args=ap.parse_args();start=time.perf_counter()
    name='fullincident_'+args.chart+'_unrestricted_third_fixed_upperconstant';data=load(str(OUT/(name+'_fiber.sobj')));M=data['connection'];L=M.base_ring();R=L.ring();Z=R.gen();F=R.base_ring();v=F(2);N=F(3);d=M.nrows();x0=v**2*N**2;remaining=data['remainder']
    def at(f,a):
        if not f.denominator()(a):raise ArithmeticError('singular rational expression: evaluation not licensed')
        return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*Z))/f.denominator()(v**2*Z)
    def delta(row):return row.apply_map(shift)*M-row
    def res(f,a):
        if f.denominator()(a):return F(0)
        h=L(Z-a)*f
        return at(h,a)
    points=[v**(2*j) for j in range(args.chain_length)]
    for a in points:
        if any(not f.denominator()(a) for f in M.list()):raise ArithmeticError('transport is not regular on proposed parent chain')
        if any(res(f,a) for f in remaining):raise ArithmeticError('target has a retained parent-chain pole')
        if any(res(f,a) for candidate in data['candidates'] for f in candidate['difference']):raise ArithmeticError('existing ansatz already uses this orbit')
    # Highest pole cannot be cancelled by the shifted next parent (absent from
    # the finite chain). Descending, the -I blocks force every parent coefficient
    # zero. Retain the entire coupled residue matrix rather than using ranks alone.
    residue_matrix=matrix(F,d*len(points),d*len(points));parent_candidates=[]
    for j,a in enumerate(points):
        shape=L(1)/(Z-a)-1/(x0-a)
        for k in range(d):
            row=vector(L,d);row[k]=shape;difference=delta(row);parent_candidates.append(dict(pole=a,coordinate=k,flux=row,difference=difference))
            for i,b in enumerate(points):
                values=[res(f,b) for f in difference]
                if i==j and values!=[-F(1) if c==k else F(0) for c in range(d)]:raise ArithmeticError('same-parent residue is not -I')
                for c,value in enumerate(values):residue_matrix[i*d+c,j*d+k]=value
    if residue_matrix.rank()!=residue_matrix.ncols():raise ArithmeticError('parent chain contains genuine homogeneous freedoms')
    # Independent coefficient-space extension of the saved failed ansatz. This
    # records whether the omitted parent class actually changes solvability.
    all_candidates=data['candidates']+parent_candidates;common=lcm([f.denominator() for f in remaining]+[f.denominator() for row in all_candidates for f in row['difference']]);cleared=[vector(R,[R(common*f) for f in row['difference']]) for row in all_candidates];rhs_polys=[R(common*f) for f in remaining];degree=max([int(f.degree()) for f in rhs_polys]+[int(f.degree()) for row in cleared for f in row]);A=matrix(F,d*(degree+1),len(all_candidates));rhs=vector(F,d*(degree+1))
    for i,f in enumerate(rhs_polys):
        for k,c in enumerate(f.list()):rhs[i*(degree+1)+k]=c
    for j,row in enumerate(cleared):
        for i,f in enumerate(row):
            for k,c in enumerate(f.list()):A[i*(degree+1)+k,j]=c
    rank=int(A.rank());augmented=int(A.augment(matrix(F,list(rhs)).transpose()).rank())
    report=dict(status='parent_flux_orbit_does_not_repair_this_ansatz',chart=args.chart,quotient_dimension=d,parent_poles=[str(a) for a in points],parent_residue_matrix_rank=int(residue_matrix.rank()),parent_coefficients_forced_zero=True,transport_regular_at_parent_points=True,target_and_old_candidates_regular_at_parent_points=True,extended_rows=A.nrows(),extended_columns=A.ncols(),rank=rank,augmented_rank=augmented,actual_source_slice_at_k3_zero_not_assumed_zero=True,flux_at_k3_zero_not_evaluated=True,finite_field_fiber_only=True,characteristic_zero_completeness=False,source_specific_face_relations_unresolved=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    if rank==augmented:report['status']='extended_parent_ansatz_consistent'
    save(dict(source=data,residue_matrix=residue_matrix,parent_candidates=parent_candidates,extended_matrix=A,extended_rhs=rhs,report=report),str(OUT/(name+'_parent_orbit.sobj')));(OUT/(name+'_parent_orbit.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
