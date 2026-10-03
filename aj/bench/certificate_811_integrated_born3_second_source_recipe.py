"""Exact original born3 strict-k2 transport from actual source44 endpoint.

Compare the immutable original eleven-state matrix through the literal
44-to-born3 endpoint embedding. Tail3 is explicitly injective; no opaque
birth/source identity or singular endpoint extension is inferred.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix
from certificate_811_local import OUT


def main():
    start=time.perf_counter();paths=[OUT/'actual_integrated_third_source_char0.sobj',OUT/'actual_integrated_third_endpoint_bridge.sobj',OUT/'actual_integrated_birth_strata.sobj']
    third,endpoint,births=[load(str(p)) for p in paths]
    P=PolynomialRing(QQ,['v','N','X2','X3']);G=P.fraction_field();v,N,Y,Z=map(G,P.gens());q=v**2
    def original(f):
        def pol(p):return sum((G(c)*v**a*N**b*Y**y*Z**z for (a,b,y,z),c in p.dict().items()),G(0))
        return pol(f.numerator())/pol(f.denominator())
    def coefficient(f):
        def pol(p):return sum((G(c)*v**a*N**b*Z**z for (a,b,z),c in p.dict().items()),G(0))
        return pol(f.numerator())/pol(f.denominator())
    def nested(f):
        def pol(p):return sum((coefficient(c)*Y**i for i,c in enumerate(p.list())),G(0))
        return pol(f.numerator())/pol(f.denominator())
    def born_coeff(f):
        def pol(p):
            out=G(0)
            for (a,b,x,y,z),c in p.dict().items():
                if x or z or y%2:raise ArithmeticError('original born3 strict index has unsquared or born-axis dependence')
                out+=G(c)*v**a*N**b*Y**(y//2)
            return out
        return pol(f.numerator())/pol(f.denominator())
    def atZ(f):
        den=f.denominator()(v,N,Y,N**2)
        if not den:raise ArithmeticError('original second44 connection has a third endpoint pole')
        return G(f.numerator()(v,N,Y,N**2))/den
    E=endpoint['endpoint44_to_born3_source11'].apply_map(original).change_ring(G)
    Es=E.apply_map(lambda f:G(f.numerator()(v,N,q*Y,Z))/f.denominator()(v,N,q*Y,Z)).change_ring(G)
    M2=third['original_second44_connection'].apply_map(nested).change_ring(G)
    face=M2.apply_map(atZ).change_ring(G)
    born=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    B2=born['readout_transports'][1].apply_map(born_coeff).change_ring(G)
    if face*E!=Es*B2:raise ArithmeticError('original actual44 endpoint-to-born3 strict k2 matrix identity fails')
    tail3rows=[4*i+3 for i in range(11)];c=E[3,0]
    if E.matrix_from_rows(tail3rows)!=c*matrix.identity(G,11) or Es.matrix_from_rows(tail3rows)!=c*matrix.identity(G,11):raise ArithmeticError('literal endpoint tail3 does not give the original scalar injective selector')
    if not c:raise ArithmeticError('literal endpoint injectivity scalar is zero')
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    def pair(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()))
    factors={}
    def factor(p):
        if p not in factors:
            fs=p.factor();unit=QQ(fs.unit());rebuilt=P(unit);rows=[]
            for a,m in fs:
                rebuilt*=a**m;rows.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt!=p:raise ArithmeticError('original born3 denominator factor recipe fails')
            factors[p]=dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=rows)
        return factors[p]
    def entry(f):return dict(original_fraction=pair(f),denominator_factor_recipe=factor(f.denominator()))
    report=dict(schema='actual.born3.strict.k2.from.source44.endpoint.recipe.v1',variables=list(P.variable_names()),
        sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        original_born3_affine16_to_invariant11=list(map(int,endpoint['born3_selected_affine_indices'])),
        original_endpoint_source44_tail3_rows=tail3rows,original_endpoint_tail3_scalar=entry(c),
        original_born3_strict_k2_connection11_sparse=[dict(row=i,column=j,**entry(B2[i,j])) for i in range(11) for j in range(11) if B2[i,j]],
        original_second44_third_endpoint_sparse=[dict(row=i,column=j,**entry(face[i,j])) for i in range(44) for j in range(44) if face[i,j]],
        original_endpoint_E44_reference=dict(path='actual_integrated_third_endpoint_bridge.json',sha256=hashlib.sha256((OUT/'actual_integrated_third_endpoint_bridge.json').read_bytes()).hexdigest(),key='endpoint44_to_born3_source11'),
        exact_original_endpoint_matrix_identity_coordinates=44*11,exact_original_injective_tail3_coordinates=11*11,
        identity='M2_44(v,N,Y,N²)*E44(v,N,Y)=E44(v,N,v²Y)*Kborn3_11(v,N,Y)',
        source_proof_recipe='Apply actual source44 strict k2 law at k3=n and both actual endpoint bindings; select rows[3,7,...,43] and cancel the QGeneric-nonzero scalar c3.',
        actual_scope='k2<n, k3=n; no second endpoint transport is evaluated',
        genuine_affine15_child_retained=True,original_preproduct_denominators_retained_by_source_references=True,
        characteristic_zero=True,actual_born3_k2_kernel_binding_complete=False,no_opaque_source_or_annihilation_premise=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_born3_second_source_recipe.json';path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        endpoint_matrix_entries=44*11,nonzero_born3_connection_entries=sum(bool(f) for f in B2.list()),seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()
