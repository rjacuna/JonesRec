"""Pinned unexpanded selected physical e0 second-axis source obligations.

Only sparse selectors, original nested F pairs and existing fraction pointers
are assembled.  No transport or endpoint source law is assumed or inferred.
"""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
    'actual_physical_e0_pullback_char0_recipe.json':'2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff',
    'actual_physical_first_C44_original_compact_comparison.json':'d17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5',
    'actual_integrated_third_endpoint_selected_recipe_char0.json':'929803f36cc39ab1e859bb5d35ad228a959a5f0bd307007b0f4303f5365d2e77',
    'actual_integrated_third_selected_primitive_recipe_char0_rows4.json':'9bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e',
    'actual_integrated_terminal_constraint.json':'a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432'}


def main():
    sources=[];data={}
    for name,pin in PINS.items():
        p=OUT/name;raw=p.read_bytes()
        if hashlib.sha256(raw).hexdigest()!=pin:
            raise ValueError('selected physical second source pin differs: '+name)
        data[name]=json.loads(raw);sources.append(dict(path=str(p),sha256=pin,bytes=len(raw)))
    selected=data['actual_physical_e0_pullback_char0_recipe.json']
    first=data['actual_physical_first_C44_original_compact_comparison.json']
    chart=data['actual_integrated_third_endpoint_selected_recipe_char0.json']
    connection=data['actual_integrated_third_selected_primitive_recipe_char0_rows4.json']
    et=data['actual_integrated_terminal_constraint.json']
    if chart['variables']!=['v','N','X2','X3'] or connection['variables']!=chart['variables'] or et['variables']!=chart['variables']:
        raise ValueError('selected source variable ordering differs')
    if et['retained_indices']!=connection['terminal12_source44_selectors']:
        raise ValueError('actual terminal source selectors differ')
    catalog=[];ids={};flux=[]
    for col,raw in selected['original_second_flux44_row0_nested']:
        key=json.dumps(raw,sort_keys=True,separators=(',',':'))
        if key not in ids:
            ids[key]=len(catalog);catalog.append(raw)
        flux.append([col,ids[key]])
    if len(flux)!=32 or len(catalog)!=14:
        raise ValueError('original physical second primitive support differs')
    crow=selected['vectors']['original_C174_physical_row']
    quotient=[[col,f] for col,f in crow if col<130]
    lower=[[col-130,f] for col,f in crow if 130<=col<162]
    upper=[[col-162,f] for col,f in crow if 162<=col]
    if list(map(len,[quotient,lower,upper]))!=[94,18,8]:
        raise ValueError('original physical C174 three-part row support differs')
    basis={r['quotient130_row']:r for r in chart['sparse_original_B130_rows']}
    B=[[j,basis[j]['original_source44_column'],basis[j]['shape_index'],basis[j]['original_ambient176_row']]
       for j,_ in quotient]
    flux_columns={col for col,_ in flux}
    M=[r for r in connection['original_second44_connection'] if r['row'] in flux_columns]
    if len(M)!=86 or len({r['fraction_id'] for r in M})!=21:
        raise ValueError('selected original second connection support differs')
    source_coordinates=[dict(column=i,incident=i//4,tail=i%4,
        kind='genuine first-created child' if i>=40 else 'actual finite first volume',
        original_reduced52_column=connection['original_reduced52_source44_selectors'][i],
        original_affine56_column=connection['original_affine56_source44_selectors'][i]) for i in range(44)]
    result=dict(schema='actual.physical.e0.second.primitive.unexpanded.source.schema.v1',
        sources=sources,variables=['v','N','Y','Z'],natural_parameters='N=v^n,Y=(v^k2)^2,Z=(v^k3)^2',
        source44_coordinates=source_coordinates,
        compact_first44_reference=dict(source_sha256=PINS['actual_physical_first_C44_original_compact_comparison.json'],
            key='compact_definitions; comparisons3; exact_original36_to_compact3_map',
            sparse_source44_to_compact3=first['exact_original36_to_compact3_map']),
        original_nested_F44_catalog14=catalog,original_F44_sparse32=flux,
        original_nested_coefficient_variables=['v','N','Z'],original_integrated_variable='Y',
        shifted_F_rule='Replace Y by v^2*Y, keeping v,N,Z fixed before multiplication.',
        original_C174_fraction_catalog_reference=dict(source_sha256=PINS['actual_physical_e0_pullback_char0_recipe.json'],
            key='literal_fraction_catalog',variables=['v','N','T'],T_role='Z'),
        original_Cq130_sparse94=quotient,original_negative_lower32_sparse18=lower,
        original_COMBINED_upper12_sparse8=upper,
        selected_B130_source44_shape_pointers94=B,
        B_pointer_columns=['quotient130_row','source44_column','shape_index','original_ambient176_row'],
        literal_four_shapes=[r['literal_flat_fraction_pair'] for r in chart['literal_four_shapes']],
        selected_original_M2_sparse86=M,
        selected_M2_fraction_catalog_reference=dict(source_sha256=PINS['actual_integrated_third_selected_primitive_recipe_char0_rows4.json'],
            key='literal_coefficient_catalog; original_K2_incident_records',variables=['v','N','X2','X3'],
            specialization='X2=Y,X3=Z; retain original denominators and every incident preproduct guard'),
        actual_lower32_source44_selectors=connection['lower32_source44_selectors'],
        actual_terminal12_source44_selectors=connection['terminal12_source44_selectors'],
        original_El_reference=dict(source_sha256=PINS['actual_integrated_third_selected_primitive_recipe_char0_rows4.json'],key='original_lower32_embedding'),
        original_Et_reference=dict(source_sha256=PINS['actual_integrated_terminal_constraint.json'],key='physical44_embedding'),
        local_coefficient_identity='Cfirst44(Y,Z)=Cq0(Z)*B130(Y)+F44(v^2*Y,Z)*M2_44(Y,Z)-F44(Y,Z)',
        local_actual_source_identity='dot Cfirst44 S44(k2)=sum_j<130 Cq0[j]*dot B130[j] S44(k2)+flux(k2+1)-flux(k2), only k2<n using proved actual k2 shift',
        actual_source44_api='ThirdEndpointSource811.serializedSource44; columns0..39 genuine volumes,40..43 genuine child4',
        local_actual_shift_api='SecondSourceAssembly811.actual_serialized_k2 (strict k2<n)',
        lower_face=dict(coefficient='-F44(1,Z)*El44x32',source_api='SecondSourceLower811.actual_lower_family',
            scope='all natural n,k3',original_lower_sparse18_is_signed=True),
        canonical_primitive_top=dict(coefficient='((F44(v^2*Y,Z)*M2_44(Y,Z))*Et44x12(N,Y,Z)) evaluated at Y=N^2 after contraction/cancellation',
            source='actual old terminal12(v,n,k3)',same_color_source_image_api='TerminalOriginalBinding811.actual_original_contraction',
            top_source_identity_proved=False,raw_M2_at_Y_N2_used=False,
            actual_regularized_flux_endpoint_required=True,
            warning='Et proves the actual same-color source image; it does not by itself identify the canceled future primitive value.'),
        true_new_second_face=dict(source='serializedSource44(v,n+1,n+1,k3)[0]',
            equivalent_definition='genuine new-color physical first box at k2=n+1, including the true new first-index child',
            coefficient_recipe='row0(Et at N->v*N, X2=v^2*N^2) acting on actual new terminal12; original producer then used Cu to express it on old terminal12',
            actual_new_face_source_identity_proved=False,actual_Cu_terminal_diagonal_source_law_assumed=False,
            helper_current_module='PhysicalSecondCreated811'),
        combined_upper_recipe='original_COMBINED_upper12_sparse8 equals canonical primitive top plus genuine new-second-face coefficient, but their actual source proofs are separate',
        finite_assembly_api='SelectedMomentAssembly.contracted_terminal; requires strict interior and independently bound contracted top; works at n=0',
        known_kernel_sources=['PhysicalFirstBorn811.actual_first_source_row','SecondSourceAssembly811.actual_serialized_k2',
            'SecondSourceLower811.actual_lower_family','TerminalOriginalBinding811.actual_original_contraction'],
        missing_selected_obligations=['literal local44 coefficient binding with all original guards',
            'actual regularized/canonical primitive top value without singular M2 evaluation',
            'genuine new k2=n+1 source face coefficient binding'],
        original_first_C44_source_binding_and_literal_comparison_separate=True,
        existing_generic_QQ_coefficient_replay_pinned=True,new_expanded_coefficient_replay_performed=False,
        no_full_M174_source_law_required_for_this_e0_step=True,
        independent_adjacent_actual_finite_source_replay_artifacts=['actual_physical_e0_pullback_n2.json','actual_physical_e0_pullback_n3.json'],
        source_zero_or_Ann_assumption_used=False,quotient_required_zero_independently=False,
        original_raw_operator_sha256=selected['original_raw_operator_sha256'],raw_target_divided=False,
        all_index_selected_actual_source_binding_complete=False,target_invariant_family_proved=False,ann_all_proved=False)
    destination=OUT/'actual_physical_e0_second_primitive_source_schema.json'
    if destination.exists():
        if json.loads(destination.read_text())!=result:
            raise ValueError('preserve completed selected second primitive schema')
    else:
        destination.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(dict(artifact=dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
        bytes=destination.stat().st_size),source44=44,F_sparse=32,F_unique=14,Cq_sparse=94,M_selected=86,
        canonical_top_and_true_new_face_separate=True,heavy_computation_launched=False)),flush=True)


if __name__=='__main__':
    main()
