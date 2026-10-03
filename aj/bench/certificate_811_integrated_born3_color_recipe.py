"""Portable literal fractions for the exact born3 fifty-five moment chart.

Keep original source/index/color entries, both endpoint rows, all unique
denominator products with their units and multiplicities, and actual row
maps. This export does not assert any source or annihilation relation.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load
from certificate_811_local import OUT


def main():
    start=time.perf_counter();path=OUT/'actual_integrated_born3_final_color_pilot_0_55_forcing_0_0_char0.sobj'
    data=load(str(path));report=data['report']
    if not report['characteristic_zero'] or report['checked_color_rows']!=55 or report['future_source_image_dimension']:
        raise ArithmeticError('original characteristic-zero fifty-five moment chart is incomplete')
    P=PolynomialRing(QQ,['v','N','Y']);G=P.fraction_field();v,N,Y=map(G,P.gens())
    def scalar(c):
        def poly(a):return sum((G(c)*v**i*N**j for (i,j),c in a.dict().items()),G(0))
        return poly(c.numerator())/poly(c.denominator())
    def rational(f):
        def poly(a):return sum((scalar(c)*Y**i for i,c in enumerate(a.list())),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def terms(a):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(a.dict().items())]
    denids={};denrecords=[]
    def denominator(a):
        if a not in denids:
            fs=a.factor();unit=QQ(fs.unit());rebuilt=P(unit);factors=[]
            for f,m in fs:
                rebuilt*=f**m;factors.append(dict(polynomial=terms(f),multiplicity=int(m)))
            if rebuilt!=a:raise ArithmeticError('original born3 denominator product reconstruction fails')
            denids[a]=len(denrecords);denrecords.append(dict(id=denids[a],original_polynomial=terms(a),
                rational_unit_numerator=str(unit.numerator()),rational_unit_denominator=str(unit.denominator()),factors=factors))
        return denids[a]
    def record(f):
        f=G(f)
        return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()),denominator_product_id=denominator(f.denominator()))
    def sparse(a,convert):return [dict(column=i,**record(convert(f))) for i,f in enumerate(a) if f]
    def source_matrix(A):return [dict(row=i,column=j,**record(rational(A[i,j]))) for i in range(A.nrows()) for j in range(A.ncols()) if A[i,j]]
    rows=[];coefficient_replays=0
    for r in data['color_records']:
        literal=r['original_color_row11'].apply_map(rational);flux=r['flux11'].apply_map(rational)
        originalM=data['M'].apply_map(rational)
        shifted=flux.apply_map(lambda f:G(f.numerator()(v,N,v**2*Y))/f.denominator()(v,N,v**2*Y))
        reconstructed=shifted*originalM-flux
        for j,h in enumerate(data['shapes'][:5]):
            reconstructed+=r['coefficients'][11*j:11*(j+1)].apply_map(scalar)*rational(h)
        if reconstructed!=literal:raise ArithmeticError('portable original born3 coefficient identity replay fails')
        coefficient_replays+=11
        rows.append(dict(shape=r['shape'],coordinate=r['coordinate'],
            original_old_box_color11_sparse=sparse(literal,G),original_index_primitive11_sparse=sparse(flux,G),
            original_old_moment55_sparse=sparse(r['coefficients'],scalar),
            original_lower11_sparse=sparse(r['lower11_row'],scalar),
            original_canonical_upper11_sparse=sparse(r['canonical_upper11_row'],scalar),
            original_combined_diagonal_terminal11_sparse=sparse(r['terminal11_row'],scalar)))
    source=dict(original_remaining_index11_sparse=source_matrix(data['M']),original_color11_sparse=source_matrix(data['C']),
        original_diagonal_terminal11_sparse=sparse(data['D'].list(),scalar),
        original_moment_weights=[record(rational(h)) for h in data['shapes'][:5]],
        original_next_color_moment_weights=[record(rational(h)) for h in data['next_shapes'][:5]])
    result=dict(schema='actual.born3.finite.color55.literal.recipe.v1',variables=['v','N','Y'],
        original_selected_affine_indices=[0,1,2,4,5,6,7,8,10,11,15],
        original_source_artifacts=[dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()),report['source_artifact']],
        source=source,color_rows=rows,unique_original_denominator_products=denrecords,
        exact_original_color_coefficient_replays=coefficient_replays,characteristic_zero=True,
        exact_original_future_image_zero=True,future_image_formula='P1*M(v^2*N^2)/v^2 + P2*derivativeY(M)(v^2*N^2)/v^4 = 0; P2*M(v^2*N^2)=0',
        source_defined_moment_recipe='sum k2 in range(n+1): weight(v,N,(v^k2)^2)*actualBorn3Source11(v,n,k2)',
        original_index_scope='k2<n; retain original index preproduct guards and contract primitive*originalM before k2=n',
        original_color_scope='k2<=n; strict diagonal top uses new-color originalM at old endpoint',
        coefficient_identity='new_weight*originalC = primitive(v^2*Y)*originalM−primitive(Y)+sum old_weight*old_moment_coefficient',
        finite_source_identity='new_moments = old55 coefficients + lower*actualBorn3(0) + (canonicalUpper + newWeight(v^2*N^2)*strictDiagonal)*actualBorn3(n)',
        actual_source_laws_kernel_instantiated=False,all_generic_guard_bindings_kernel_closed=False,ann_all_proved=False,
        seconds=time.perf_counter()-start)
    output=OUT/'actual_integrated_born3_color55_char0_recipe.json';temporary=OUT/'actual_integrated_born3_color55_char0_recipe_writing.json'
    temporary.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if json.loads(temporary.read_text())!=result:raise ArithmeticError('portable born3 color literal JSON readback fails')
    temporary.replace(output)
    print(json.dumps(dict(path=str(output),sha256=hashlib.sha256(output.read_bytes()).hexdigest(),bytes=output.stat().st_size,
        denominator_products=len(denrecords),color_coefficient_replays=coefficient_replays,seconds=result['seconds'])),flush=True)


if __name__=='__main__':main()
