"""Compact immutable original-source recipe for the actual third endpoint.

Retain integer physical first-basis pairs, exact bridge entries and guards,
and the genuine created first/born3 source. This export does not insert a
hypothetical finite-source binding premise or assert a kernel theorem.
"""
import hashlib,json
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def digest(p):return dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest())
def read(p):return json.loads(p.read_text())
def sparse(A):
    return [dict(row=i,column=j,value=f) for i,row in enumerate(A['entries']) for j,f in enumerate(row) if f['numerator']]
def polynomial(terms,transform=lambda e:tuple(e)):
    out={}
    for e,n,d in terms:
        exponent=transform(e);out[exponent]=out.get(exponent,Fraction(0))+Fraction(int(n),int(d))
    return {e:c for e,c in out.items() if c}
def product(a,b):
    out={}
    for ea,ca in a.items():
        for eb,cb in b.items():
            e=tuple(x+y for x,y in zip(ea,eb));out[e]=out.get(e,Fraction(0))+ca*cb
    return {e:c for e,c in out.items() if c}
def birth_to_squared(e):
    a,b,c,d,z=e
    if c%2 or d%2 or z:raise ValueError('born3 original first coefficient has odd or born-axis dependence')
    return (a,b,c//2,d//2,0)
def endpoint_original(e):
    a,b,c,d,z=e;return (a,b+2*z,c,d,0)


def main():
    bridgepath=OUT/'actual_integrated_third_endpoint_bridge.json';birthpath=OUT/'actual_integrated_birth_source_bindings.json';physicalpath=OUT/'fullincident_boundary13_quotient_portable.json'
    bridge=read(bridgepath)
    if digest(bridgepath)['sha256']!='b8898f36c85e1f819f34dc15ed7297d18fc94acc6a912923607ac048470233b1':raise ValueError('original stable endpoint bridge changed')
    births=read(birthpath);born=next(r for r in births['strata'] if r['born_axes']==[2]);physical=read(physicalpath)
    incident=[0,1,2,4,5,6,7,8,10,11];selected=[0,1,2,4,5,6,7,8,10,11,15]
    if born['actual_readout_source_affine_coordinates']!=selected:raise ValueError('original born3 readout source coordinates changed')
    original_rows=[];coefficient_checks=0
    B=born['physical_first_basis']
    for volume,basis in enumerate(incident):
        for tail in range(4):
            oldrow=4*basis+tail;entries=physical['physical_full16_basis'][oldrow]
            entries_by_column={e['original_tensor_coordinate']:e['value'] for e in entries}
            for first_channel in range(4):
                f=entries_by_column.get(4*first_channel+tail,dict(numerator=[],denominator=[[[0,0,0,0,0],'1','1']]))
                g=B['entries'][basis][first_channel]
                fn=polynomial(f['numerator'],endpoint_original);fd=polynomial(f['denominator'],endpoint_original)
                gn=polynomial(g['numerator'],birth_to_squared);gd=polynomial(g['denominator'],birth_to_squared)
                if product(fn,gd)!=product(gn,fd):raise ValueError('original first physical/born3 coefficient cross product fails')
                coefficient_checks+=1
            if any(e['original_tensor_coordinate']%4!=tail for e in entries):raise ValueError('original physical first row does not retain its tail label')
            original_rows.append(dict(source44_row=4*volume+tail,original_full52_row=oldrow,original_incident13_row=basis,tail_index=tail,original_physical_entries=entries,born3_original_volume_coordinate=basis,born3_invariant11_coordinate=volume))
    child_rows=[dict(source44_row=40+t,tail_index=t,born3_original_affine_coordinate=15,born3_invariant11_coordinate=10,source_recipe='actual born{1} atom at k3=n; tail forced top ratios and H(n,n)/U(n) map it to actual born{1,3} atom') for t in range(4)]
    out=dict(schema='actual.third.endpoint.original.source.recipe.v1',sources=[digest(p) for p in [bridgepath,birthpath,physicalpath]],bridge_input_sources=bridge['input_artifacts'],original_physical_variables=physical['variables'],original_birth_variables=births['variables'],endpoint_variables=bridge['variables'],physical_first40_original_rows=original_rows,original_incident_selection=incident,born3_original_affine_selection=selected,born3_original_source_definitions=born['source_definitions'],born3_original_physical_first_basis13=B,born3_original_primitive_generator=born['primitive_generator'],born3_original_elimination_embedding=born['elimination_embedding'],original_born3_source_guard_denominators=born['original_guard_denominators'],actual_created_first_rows=child_rows,positive_middle_single_term_ratio=bridge['positive_middle_single_term_ratio'],negative_leaf_single_term_ratio=bridge['negative_leaf_single_term_ratio'],weighted_tail_factor=bridge['weighted_tail_factor'],endpoint44_to_born3_source11_sparse=sparse(bridge['endpoint44_to_born3_source11']),endpoint_lower32_to_born3_lower11_sparse=sparse(bridge['endpoint_lower32_to_born3_lower11']),endpoint_terminal12_to_born3_terminal11_sparse=sparse(bridge['endpoint_terminal12_to_born3_terminal11']),derived_bridge_guard_denominators=bridge['derived_bridge_guard_denominators'],factorial_ratio_recipe=bridge['source_factorial_ratio_recipe'],physical_endpoint16_recipe='I4 tensor c3*[r2*r3,r2,r3,1] with physical coordinate4*first_channel+tail_index',original_source_coordinate_order=physical['coordinate_order'],original_source_network=physical['source_network'],exact_original_integer_pair_coordinate_cross_products=coefficient_checks,kernel_source_binding_complete=False,canonical_singular_flux_extension_not_inferred=True,ann_all_proved=False)
    path=OUT/'actual_integrated_third_endpoint_provenance.json';path.write_text(json.dumps(out,separators=(',',':'))+'\n');print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=digest(path)['sha256'],exact_original_coordinate_cross_products=coefficient_checks)))


if __name__=='__main__':main()
