"""Minimal original first-k2 two-incident flux and rank4 source recipes.

Only original incident0/5 have retained first-axis flux. Original lifted52,
actual volume44, tail4 and physical16 row maps stay separate and explicit.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load
from certificate_811_local import OUT


def main():
    start=time.perf_counter()
    paths=[OUT/'fullincident_boundary13_quotient_formal.sobj',OUT/'actual_integrated_first_affine56.sobj',
           OUT/'actual_integrated_affine56_constraint.sobj',OUT/'network_flat_state.sobj',
           OUT/'fullincident_boundary13_source_bindings.json',OUT/'fullincident_boundary13_geometry.json']
    local,first,constraint,net=[load(str(p)) for p in paths[:4]]
    bindings=json.loads(paths[4].read_text());geometry=json.loads(paths[5].read_text())
    keep=list(map(int,geometry['actual_readout_reachable_indices']));Fl=local['first_axis_physical_fluxes'][0]
    retained_support=[i for i in keep if any(Fl.row(i))]
    if retained_support!=list(range(4))+list(range(20,24)):raise ArithmeticError('minimal original first-k2 flux support changed')
    P=PolynomialRing(QQ,['v','N','X1','X2','X3']);G=P.fraction_field();v,N,X,Y,Z=map(G,P.gens())
    def coeff(f):
        def poly(p):return sum((G(c)*v**a*N**b*Y**y*Z**z for (a,b,y,z),c in p.dict().items()),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def flat(f):
        def poly(p):return sum((coeff(c)*X**i for i,c in enumerate(p.list())),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def network(f):
        def poly(p):
            if any(any(e[j]%2 for j in (2,3,4)) for e in p.dict()):raise ArithmeticError('minimal first-k2 tail coefficient has odd powers')
            return sum((G(c)*v**a*N**b*X**(x//2)*Y**(y//2)*Z**(z//2) for (a,b,x,y,z),c in p.dict().items()),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    def pair(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()))
    def factor(p):
        fs=p.factor();unit=QQ(fs.unit());rebuilt=p.parent()(unit);records=[]
        for f,m in fs:
            rebuilt*=f**m;records.append(dict(polynomial=terms(f),multiplicity=int(m)))
        if rebuilt!=p:raise ArithmeticError('original first-k2 denominator factor recipe fails')
        return dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=records)
    def record(f):return dict(original_fraction=pair(f),exact_denominator_factors=factor(f.denominator()))
    def future_zero_order(f):
        if not f.denominator()(v,N,v**2*N**2,Y,Z):raise ArithmeticError('original first flux is not regular at the future endpoint')
        return sum(int(m) for a,m in f.numerator().factor() if not a(v,N,v**2*N**2,Y,Z))
    scalar_records=[r for r in bindings['records'] if r['direction']==1 and r['basis_index'] in [0,5]]
    if len(scalar_records)!=2:raise ArithmeticError('minimal actual first-k2 scalar laws missing')
    # The true tail K2 matrix has no first-index dependence. It multiplies
    # every scalar primitive before the original first-index difference.
    tail2=net['vertex_transports'][2][0].apply_map(network).change_ring(G)
    if any(f.numerator().degree(P.gen(2))>0 or f.denominator().degree(P.gen(2))>0 for f in tail2.list()):raise ArithmeticError('outside first-k2 tail retains first index')
    scalar_basis=local['incident_basis'];scalar_flux={r['basis_index']:r['flux'] for r in local['local_records'] if r['direction']==1 and r['basis_index'] in [0,5]}
    physical_records=[];checks=0
    for original_row in retained_support:
        basis_index=original_row//4;t=original_row%4;out=Fl.row(original_row).apply_map(flat)
        scalar=scalar_flux[basis_index]
        # node2 first axis acts on tail coordinate0; leaf3 is unchanged.
        expected=[]
        for incident_column in range(4):
            for tail_column in range(4):
                expected.append(flat(scalar[incident_column])*tail2[t//2,tail_column//2] if t%2==tail_column%2 else G(0))
        if list(out)!=expected:raise ArithmeticError('original first-k2 physical flux differs from scalar primitive times actual tail')
        checks+=16
        physical_records.append(dict(original_lifted52_row=original_row,actual_volume44_row=keep.index(original_row),
            original_incident_basis_index=basis_index,tail4_coordinate=t,
            original_physical16_sparse=[dict(column=j,future_endpoint_zero_order=future_zero_order(f),**record(f)) for j,f in enumerate(out) if f],
            canonical_first_upper_original_incident_mask=[dict(physical16_column=j,first_incident_column=j//4,
                required_flux_zero_order=2 if j//4==3 else 1,actual_flux_zero_order=future_zero_order(f)) for j,f in enumerate(out) if f],
            original_preproduct_denominator_guards=[terms(flat(f).denominator()) for f in Fl.row(original_row) if f]))
    E=constraint['elimination_embedding'];G4=constraint['generator']
    source_entries=[]
    for i in range(4):
        source_entries.append(dict(tail4_coordinate=i,original_source_constraint_nonzero=[dict(affine56_column=j,**record(coeff(f))) for j,f in enumerate(G4.row(i)) if f],
            original_eliminated_volume44_row=40+i,original_incident_basis_index=12,
            original_retained52_row_map=list(map(int,constraint['retained_indices']))))
    source_identity_checks=0
    for i in range(4):
        if G4[i,40+i]!=1:raise ArithmeticError('rank4 source primitive leading slot changed')
        if any(G4[i,40+j] for j in range(4) if i!=j):raise ArithmeticError('rank4 source primitive couples eliminated tail slots')
        source_identity_checks+=56
    report=dict(schema='actual.first.k2.two.incident.flux.rank4.recipe.v1',variables=list(P.variable_names()),
        sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        actual_volume44_original_lifted52_selectors=keep,original_retained_incident_basis_indices=[0,1,2,4,5,6,7,8,10,11,12],
        original_nonzero_flux_incident_basis_indices=[0,5],original_nonzero_flux_lifted52_rows=retained_support,
        exact_other_retained_first_axis_flux_zeros=4*(len(keep)-len(retained_support)),
        original_K2_scalar_incident_records=scalar_records,original_physical_first_axis_flux_rows=physical_records,
        original_outside_K2_node2_first_index_tail_sparse=[dict(row=i,column=j,**record(tail2[i,j])) for i in range(2) for j in range(2) if tail2[i,j]],
        original_source_rank4_primitive_rows=source_entries,exact_original_physical_flux_product_replays=checks,
        exact_original_rank4_source_pivot_replays=source_identity_checks,
        quantum_second_index_gauge_is_already_in_scalar_incident_K2=True,
        first_axis_normalization='original shifted primitive has the exact first-index weight D: qn(k1+1)^2*qn(n-k1)*qn(n+k1+2); retain preproduct guards and contract before k1=n canonical endpoint',
        source_lower_sign='original k1 telescope contributes minus F(1)*actualLowerFace16; the full lower8 correction is retained before rank4 source elimination',
        actual_source_constraint_kernel_binding='RankFourPrimitiveBinding811.literal_source_constraint, natural k2<=n',
        original_K2_source_scope='k2<n; first finite k1 box and every original scalar/tail preproduct denominator',
        actual_source44_k2_law_kernel_binding_complete=False,no_opaque_source_or_annihilation_premise=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_first_k2_two_incident_recipe.json';path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        physical_flux_product_entries=checks,actual_volume44_nonzero_flux_rows=[keep.index(i) for i in retained_support],seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()
