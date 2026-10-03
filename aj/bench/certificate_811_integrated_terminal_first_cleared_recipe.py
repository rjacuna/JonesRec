"""Canceled terminal first-pair matrix and literal original Hgen tensor bridge.

Keep the raw strict-interior weighted pair as provenance. The cleared
unweighted pair and divided primitive c are endpoint regular and replay
the actual two-state row defect without separately evaluating raw M4.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix
from certificate_811_local import OUT


def main():
    started=time.perf_counter();paths=[OUT/'actual_integrated_terminal_two_first_primitive_char0.sobj',OUT/'actual_integrated_terminal_constraint.sobj']
    p,original=[load(str(path)) for path in paths];M=p['original_first_connection4x4'];L=M.base_ring();R=L.ring();K=R.base_ring()
    v,N=map(K,K.ring().gens());X=R.gen();e=N**2;D=p['original_shifted_preproduct_D'];E=p['actual_negative_terminal_embedding4x2']
    U=-D*M
    if any(not f.denominator()(e) for f in U.list()):raise ArithmeticError('canceled unweighted first pair is not endpoint regular')
    def at(f):return K(f.numerator()(e))/f.denominator()(e)
    def full(f):
        if any(y or z for a in [f.numerator(),f.denominator()] for i,j,y,z in a.dict()):
            raise ArithmeticError('original full Hgen retains second/third index dependence')
        def poly(a):return sum((K(c)*v**i*N**j for (i,j,y,z),c in a.dict().items()),K(0))
        return poly(f.numerator())/poly(f.denominator())
    H=original['stages'][0]['generator'].apply_map(full).change_ring(K)
    G=p['actual_terminal_scalar_constraints2x8']
    if H!=G.tensor_product(matrix.identity(K,2)):raise ArithmeticError('literal original Hgen4 differs from the two-scalar constraint tensorI2')
    P=PolynomialRing(QQ,['v','N','X1']);FG=P.fraction_field();vg,Ng,Xg=map(FG,P.gens())
    def scalar(f):
        def poly(a):return sum((FG(c)*vg**i*Ng**j for (i,j),c in a.dict().items()),FG(0))
        return poly(f.numerator())/poly(f.denominator())
    def flat(f):
        def poly(a):return sum((scalar(K(c))*Xg**i for i,c in enumerate(a.list())),FG(0))
        return poly(f.numerator())/poly(f.denominator())
    def terms(a):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(a.dict().items())]
    catalog=[];ids={};factors={}
    def factor(a):
        if a not in factors:
            f=a.factor();unit=QQ(f.unit());rebuilt=P(unit);records=[]
            for b,m in f:rebuilt*=b**m;records.append(dict(polynomial=terms(b),multiplicity=int(m)))
            if rebuilt!=a:raise ArithmeticError('canceled terminal pair factor recipe fails')
            factors[a]=dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=records)
        return factors[a]
    def entry(f,kind='nested'):
        g=flat(f) if kind=='nested' else scalar(f)
        if g not in ids:
            ids[g]=len(catalog);catalog.append(dict(id=ids[g],numerator=terms(g.numerator()),denominator=terms(g.denominator()),
                exact_numerator_factor_recipe=factor(g.numerator()),exact_denominator_factor_recipe=factor(g.denominator())))
        return ids[g]
    def rowrec(row,kind='nested'):return [dict(column=i,fraction_id=entry(f,kind)) for i,f in enumerate(row) if f]
    def matrec(A,kind='nested'):return dict(rows=A.nrows(),columns=A.ncols(),entries=[
        dict(row=i,column=j,fraction_id=entry(A[i,j],kind)) for i in range(A.nrows()) for j in range(A.ncols()) if A[i,j]])
    rows=[]
    for rec in p['records']:
        b,bs,c=rec['physical_flux4'],rec['shifted_flux4'],rec['divided_shifted_flux4'];target=rec['actual_terminal_constraint_first_row2']
        if bs!=D*c or (-c*U-b)*E!=target:raise ArithmeticError('literal endpoint-regular cleared first pair row defect fails')
        if any(not f.denominator()(e) for f in c):raise ArithmeticError('canceled divided first primitive is not endpoint regular')
        if (-c*U-b).apply_map(at)*E.apply_map(at)!=target.apply_map(at):raise ArithmeticError('cleared terminal row replay fails at actual first endpoint')
        rows.append(dict(scalar_constraint_row=int(rec['row']),physical_flux4=rowrec(b),original_shifted_flux4=rowrec(bs),
            canceled_divided_shifted_flux4=rowrec(c),actual_effective_first_constraint_integrand2=rowrec(target),
            endpoint_canceled_divided_flux4=rowrec(c.apply_map(at),'scalar'),
            endpoint_cleared_pair_row_defect4=rowrec((-c*U-b).apply_map(at),'scalar'),
            endpoint_effective_row_defect2=rowrec(target.apply_map(at),'scalar'),
            shifted_bs_equals_D_times_c=True,cleared_actual_effective_two_coordinates_replayed=True,
            first_endpoint_replay_without_raw_M4_evaluation=True))
    report=dict(schema='actual.terminal.first.cleared.pair.and.Hgen.recipe.v1',variables=list(P.variable_names()),
        sources=[dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()) for path in paths],
        original_strict_weighted_pair4x4=matrec(M),original_quantum_preproduct_D_fraction_id=entry(D),
        canceled_unweighted_pair4x4=matrec(U),canceled_unweighted_pair4x4_at_first_endpoint=matrec(U.apply_map(at),'scalar'),
        actual_negative_terminal_embedding4x2=matrec(E),original_Hgen4x16=matrec(H,'scalar'),scalar_constraints2x8=matrec(G,'scalar'),
        exact_original_Hgen_equals_scalar_constraints_tensor_I2=True,exact_unweighted_pair_equals_minus_D_times_weighted_pair=True,
        scalar_first_primitive_rows=rows,literal_fraction_catalog=catalog,
        cleared_identity='((-c)*unweightedPair4-b)*Eneg4x2 = actualFirstConstraint2; bs=b(qX)=D*c',
        raw_weighted_pair_guard_scope='k1<n only; X1=N^2 is never substituted into raw M4',
        canceled_unweighted_and_divided_c_guard_scope='all0<=k1<=n; endpoint X1=N^2 is regular after literal rational cancellation',
        original_denominator_products_and_rational_units_retained=True,characteristic_zero_coefficient_replays=True,
        kernel_actual_finite_source_constraints_complete=False,independent_Hgen_zero_premise=False,ann_all_proved=False,
        seconds=time.perf_counter()-started)
    path=OUT/'actual_integrated_terminal_two_first_cleared_recipe_char0.json'
    if path.exists():raise ValueError('preserve immutable terminal first-cleared portable recipe')
    path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),bytes=path.stat().st_size,
        literal_fraction_count=len(catalog),exact_original_Hgen_tensor_coordinates=64,canceled_pair_endpoint_coordinates=16,seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()
