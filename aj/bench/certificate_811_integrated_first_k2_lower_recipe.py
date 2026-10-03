"""Actual first-K2 two-incident lower cancellation and true child coupling.

Keep the original lower8 embedding, rank4 source primitive, both scalar
flux masks and the real source44 row selectors. Every identity is over QQ.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();paths=[OUT/'actual_integrated_first_affine56.sobj',OUT/'actual_integrated_affine56_constraint.sobj',
        OUT/'network_flat_state.sobj',OUT/'fullincident_boundary13_source_bindings.json',OUT/'fullincident_boundary13_geometry.json']
    first,constraint,net=[load(str(p)) for p in paths[:3]];data=json.loads(paths[3].read_text());geometry=json.loads(paths[4].read_text())
    P=PolynomialRing(QQ,['v','N','X1','X2','X3']);G=P.fraction_field();v,N,X,Y,Z=map(G,P.gens())
    def pol(xs):return P({tuple(map(int,e)):QQ(a)/QQ(b) for e,a,b in xs})
    def decode(pair):return G(pol(pair['numerator']))/pol(pair['denominator'])
    def coefficient(f):
        def poly(p):return sum((G(c)*v**a*N**b*Y**y*Z**z for (a,b,y,z),c in p.dict().items()),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def network(f):
        def poly(p):
            if any(any(e[j]%2 for j in (2,3,4)) for e in p.dict()):raise ArithmeticError('first-K2 lower tail has unsquared powers')
            return sum((G(c)*v**a*N**b*X**(x//2)*Y**(y//2)*Z**(z//2) for (a,b,x,y,z),c in p.dict().items()),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def atLower(f):
        d=f.denominator()(v,N,1,Y,Z)
        if not d:raise ArithmeticError('original first flux has a first lower guard pole')
        return G(f.numerator()(v,N,1,Y,Z))/d
    L16=first['actual_lower_embedding'].apply_map(coefficient).change_ring(G)
    Einc=L16.matrix_from_rows_and_columns([0,4,8,12],[0,4])
    if L16!=Einc.tensor_product(matrix.identity(G,4)):raise ArithmeticError('original lower16-to8 is not the real incident embedding times unchanged tail')
    C=v**6*N**4-1;Rneg=-C/(v**4*N**2*(v**2*N**2-Y));positiveTop=v**2*C/(v**2-1)
    expected=matrix(G,[[-1/(v**2-1),v**2/(v**2-1)],[-Rneg/(v**2-1),Rneg*v**2/(v**2-1)],
                       [0,positiveTop],[0,Rneg*positiveTop]])
    if Einc!=expected:raise ArithmeticError('actual first lower embedding does not equal negative ratio times positive solver basis')
    sourceG=constraint['generator'].apply_map(coefficient).change_ring(G)
    literalVolume28=sourceG[0,28];literalVolume36=sourceG[0,36]
    literalLower=sourceG[0,48];literalBirth=sourceG[0,52]
    for t in range(4):
        expected=vector(G,56);expected[28+t]=literalVolume28;expected[36+t]=literalVolume36
        expected[40+t]=1;expected[48+t]=literalLower;expected[52+t]=literalBirth
        if sourceG.row(t)!=expected:raise ArithmeticError('literal rank4 primitive has an unretained source coordinate')
    tail2=net['vertex_transports'][2][0].apply_map(network).change_ring(G)
    tail=tail2.tensor_product(matrix.identity(G,2))
    firstKeep=list(map(int,geometry['actual_readout_reachable_indices']));reducedKeep=list(range(40))+list(range(48,52))
    M44=constraint['reduced_transports'][1].matrix_from_rows_and_columns(reducedKeep,reducedKeep).apply_map(coefficient).change_ring(G)
    incident=[0,1,2,4,5,6,7,8,10,11];records=[];entrychecks=0
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    def pair(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()))
    cache={}
    def factors(p):
        if not p:return dict(unit_numerator='0',unit_denominator='1',factors=[])
        if p not in cache:
            fs=p.factor();unit=QQ(fs.unit());rebuilt=P(unit);entries=[]
            for a,m in fs:
                rebuilt*=a**m;entries.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt!=p:raise ArithmeticError('original first-K2 lower factor reconstruction fails')
            cache[p]=dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=entries)
        return cache[p]
    def record(f):return dict(original_fraction=pair(f),numerator_factors=factors(f.numerator()),denominator_factors=factors(f.denominator()))
    for rec in data['records']:
        if rec['direction']!=1 or rec['basis_index'] not in [0,5]:continue
        bs=list(map(decode,rec['flux_vector4']));b0=vector(G,list(map(atLower,bs)));a=list(map(decode,rec['coefficient_vector13']))
        originalLower=-b0*Einc;eliminatedLower=vector(G,[0,-a[12]*literalLower])
        if originalLower+eliminatedLower!=vector(G,2):raise ArithmeticError('true original lower contraction does not cancel the rank4 lower primitive')
        if rec['basis_index']==0 and (a[12] or b0[0]+Rneg*b0[1]):raise ArithmeticError('incident0 negative lower mask is not exact')
        if rec['basis_index']==5 and -b0[2]*positiveTop!=a[12]*literalLower:raise ArithmeticError('incident5 positive-leaf top lower scalar identity fails')
        child=-a[12]*literalBirth;physicalrows=[]
        for t in range(4):
            original52=4*rec['basis_index']+t;row=firstKeep.index(original52);expected=vector(G,44)
            for i,j in enumerate(incident):
                for d in range(4):expected[4*i+d]=a[j]*tail[t,d]
            for d in range(4):
                expected[28+d]-=a[12]*literalVolume28*tail[t,d]
                expected[36+d]-=a[12]*literalVolume36*tail[t,d]
            for d in range(4):expected[40+d]=child*tail[t,d]
            if expected!=M44.row(row):raise ArithmeticError('remaining first-K2 source44 coefficients differ from original scalar reduction and genuine child')
            entrychecks+=44
            physicalrows.append(dict(original_lifted52_row=original52,actual_source44_row=row,
                original_M2_source44_sparse=[dict(column=j,**record(f)) for j,f in enumerate(expected) if f]))
        records.append(dict(original_incident_basis_index=rec['basis_index'],original_b_at_first_lower4=[record(f) for f in b0],
            original_a12=record(a[12]),original_lower_contraction2=[record(f) for f in originalLower],
            original_rank4_lower_substitution2=[record(f) for f in eliminatedLower],
            exact_lower_cancellation=True,remaining_genuine_born1_child_coefficient=record(child),original_M2_rows=physicalrows,
            original_preproduct_guard_reference=rec['original_denominator_guards']))
    report=dict(schema='actual.first.k2.lower.rank4.child.coefficient.recipe.v1',variables=list(P.variable_names()),
        sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        original_negative_top_to_closed_ratio=record(Rneg),
        negative_ratio_quantum_recipe='-v^(-n-2-k2)*qn(2*n+3)/qn(n-k2+1)',
        original_positive_leaf_top_against_solverBasisT=record(positiveTop),solverBasisT='v^(2*n^2+4*n)',
        original_incident_lower16_to8_4x2=[[record(f) for f in row] for row in Einc.rows()],
        original_rank4_literal_lower=record(literalLower),original_rank4_literal_birth=record(literalBirth),
        original_rank4_retained_volume_coefficients=[dict(actual_source44_column_start=28,original_incident_basis_index=8,**record(literalVolume28)),
            dict(actual_source44_column_start=36,original_incident_basis_index=11,**record(literalVolume36))],
        original_outside_tail4_sparse=[dict(row=i,column=j,**record(tail[i,j])) for i in range(4) for j in range(4) if tail[i,j]],
        incident_records=records,exact_original_lower_embedding_coordinate_replays=128,
        exact_original_lower_scalar_cancellation_replays=4,exact_original_source_rank4_coordinate_replays=224,
        exact_original_remaining_M2_source44_coordinate_replays=entrychecks,
        source_identity='row0 lower contraction=0 and a12=0; row5 lowerT contraction=a12*literalLower; rank4 substitution cancels lower, subtracts a12 times the retained volume terms at starts28/36, and leaves -a12*literalBirth times actual tail into genuine child4',
        original_scope='k2<n and all first k1<=n; original b raw preproducts retained in strict k1 interior, canceled endpoint support mask proved separately',
        characteristic_zero=True,actual_source44_k2_kernel_binding_complete=False,
        no_source_or_annihilation_premise=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_first_k2_lower_rank4_child_recipe.json';path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        remaining_M2_source44_entries=entrychecks,lower_scalar_identities=4,seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()
