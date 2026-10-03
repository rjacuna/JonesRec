"""Separate literal inputs for104 immutable boundary13 local source laws.

Exports source/flux/coefficient vectors, shifted basis rows and original
incident matrices, independently checking their assembly. Original fractions
and denominator guards remain separate from product-cleared identities.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix,lcm
from certificate_811_local import OUT

def main():
    start=time.perf_counter();path=OUT/'fullincident_boundary13_quotient_formal.sobj';data=load(str(path));net=load(str(OUT/'network_flat_state.sobj'));P=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=P.fraction_field();v,N,X,Y,Z=map(F,P.gens())
    def coeff(f):
        def pol(a):return P({(int(aa),int(b),0,int(c),int(d)):z for (aa,b,c,d),z in a.dict().items()})
        return F(pol(f.numerator()))/pol(f.denominator())
    def flat(f):
        def pol(a):return sum((coeff(c)*X**i for i,c in enumerate(a.list())),F(0))
        return pol(f.numerator())/pol(f.denominator())
    def network(f):
        def pol(a):
            terms={}
            for (aa,b,c,d,e),z in a.dict().items():
                if c%2 or d%2 or e%2:raise ArithmeticError('network matrix entry has unsquared index variable')
                terms[(int(aa),int(b),int(c//2),int(d//2),int(e//2))]=z
            return P(terms)
        return F(pol(f.numerator()))/pol(f.denominator())
    def shift(f,d):
        xs=[v,v*N,X,Y,Z] if d==3 else [v,N,v**2*X,Y,Z]
        return F(f.numerator()(*xs))/f.denominator()(*xs)
    def encoded(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def frac(f):
        integer_scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()]);n=P(f.numerator()*integer_scale);d=P(f.denominator()*integer_scale)
        if F(n)/d!=f:raise ArithmeticError('literal input joint integer scaling failed')
        def decode(xs):return P({tuple(e):QQ(a)/QQ(b) for e,a,b in xs})
        original=dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator()),integer_numerator=encoded(n),integer_denominator=encoded(d),joint_integer_scale=str(integer_scale))
        if F(decode(original['numerator']))/decode(original['denominator'])!=f:raise ArithmeticError('original source literal roundtrip fails')
        return original
    def mat(A):return [[frac(f) for f in row] for row in A.rows()]
    basis=data['incident_basis'].apply_map(flat).change_ring(F);connection=data['incident_connection'].apply_map(flat).change_ring(F);I=matrix.identity(F,2);K2=I.tensor_product(net['vertex_transports'][1][1].apply_map(network).change_ring(F))*network(net['scalar_index_ratios'][1]);C=net['vertex_transports'][0][-1].apply_map(network).change_ring(F).tensor_product(net['vertex_transports'][1][-1].apply_map(network).change_ring(F))*(v**2*N**2-X)/(v**4*N**2*X-1);original_matrices={1:K2,3:C};records=[]
    for rec in data['local_records']:
        d=rec['direction'];row=rec['basis_index'];source=list(map(flat,rec['source']));shifted=basis.row(row).apply_map(lambda f:shift(f,3)) if d==3 else basis.row(row)
        if list(shifted*original_matrices[d])!=source:raise ArithmeticError('separate shifted-basis/actual incident source assembly mismatch')
        records.append(dict(direction=d,basis_index=row,coefficient_vector13=[frac(coeff(f)) for f in rec['coefficients']],flux_vector4=[frac(flat(f)) for f in rec['flux']],source_vector4=[frac(f) for f in source],shifted_basis_row4=[frac(f) for f in shifted],shifted_flux_row4=[frac(shift(flat(f),0)) for f in rec['flux']],actual_source_row_assembly_characteristic_zero_checked=True,original_denominator_guards=dict(coefficients=[encoded(coeff(f).denominator()) for f in rec['coefficients']],flux=[encoded(flat(f).denominator()) for f in rec['flux']],source=[encoded(f.denominator()) for f in source],shifted_basis=[encoded(f.denominator()) for f in shifted])))
    artifact=dict(schema='JonesRec.firstincident.source.bindings.v1',source_artifact=path.name,source_artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),immutable_104_portable_path='fullincident_boundary13_quotient_portable.json',immutable_104_portable_sha256=hashlib.sha256((OUT/'fullincident_boundary13_quotient_portable.json').read_bytes()).hexdigest(),variables=list(P.variable_names()),substitution_recipe=dict(actual='v formal, N=v^n, X1=v^(2k1), X2=v^(2k2), X3=v^(2k3)',k1_shift='X1->v^2*X1',k2_basis_shift='basis has no X2 dependence so identical row',color_basis_shift='N->v*N (X1 retained)',color_original_incident='first edge gauge (v^2*N^2-X1)/(v^4*N^2*X1-1) times positiveLeafColor tensor negativeMiddleColor; outside gauge/tail retained separately',identity='source4=shiftedBasisRow4*originalIncidentMatrix; source4=shift_k1(flux4)*incidentM1 - flux4 + coefficient13*incidentBasis13',coefficient_order='incident[0,4,8,12], ascending basis indices0..12'),incident_basis13x4=mat(basis),incident_connection4x4=mat(connection),original_incident_matrices={str(d):mat(M) for d,M in original_matrices.items()},quotient_incident_matrices={str(d):mat(M.apply_map(coeff).change_ring(F)) for d,M in zip([1,3],data['firstincident_matrices'])},records=records,records_count=len(records),component_identities=4*len(records),original_fraction_source_bindings_retained=True,kernel_bindings_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start);out=OUT/'fullincident_boundary13_source_bindings.json';out.write_text(json.dumps(artifact,separators=(',',':'))+'\n');print(json.dumps(dict(path=str(out),schema=artifact['schema'],records=len(records),component_identities=4*len(records),bytes=out.stat().st_size,sha256=hashlib.sha256(out.read_bytes()).hexdigest(),seconds=artifact['seconds'])),flush=True)
if __name__=='__main__':main()
