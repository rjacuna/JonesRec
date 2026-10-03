"""Pinned pullback of the actual lower self/child law to born3 lower11.

The genuine endpoint map sends lower rows20..23 to born coordinate6 and
rows28..31 to the true affine15 child10 with identical tail fractions.
This is coefficient provenance for a source consequence, not a new zero
premise.  No Sage or symbolic rational expansion is needed.
"""
import hashlib
import json
from pathlib import Path

from certificate_811_terminal_recovery_common_readback import parse, plus, times

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
BRIDGE_PIN = 'b8898f36c85e1f819f34dc15ed7297d18fc94acc6a912923607ac048470233b1'
QROW_SOBJ_PIN = '02beeb9a6598a9e168812a4580f4ce3fbb1143c6abb5dae0d03a74df4c151496'


def origin(path, pin=None):
    raw = path.read_bytes(); digest = hashlib.sha256(raw).hexdigest()
    if pin is not None and digest != pin:
        raise ValueError('immutable original endpoint/source-row artifact differs')
    return dict(path=str(path),sha256=digest,bytes=len(raw))


def scalar4(records):
    source = parse(records,4)
    if any(e[2] or e[3] for e in source):
        raise ValueError('original lower endpoint scalar depends on X2 or X3')
    return {e[:2]:c for e,c in source.items()}


def records(polynomial):
    return [[list(e),str(c),'1'] for e,c in sorted(polynomial.items())]


def main():
    bp = OUT/'actual_integrated_third_endpoint_bridge.json'
    qp = OUT/'actual_lower_qbinomial_color_first8_char0.json'
    qs = OUT/'actual_lower_qbinomial_color_first8_char0.sobj'
    pins = [origin(bp,BRIDGE_PIN),origin(qp),origin(qs,QROW_SOBJ_PIN)]
    bridge,qrow = json.loads(bp.read_text()),json.loads(qp.read_text())
    if bridge['variables'] != ['v','N','X2','X3']:
        raise ValueError('original endpoint variable ordering differs')
    A = bridge['endpoint_lower32_to_born3_lower11']
    if (A['rows'],A['columns']) != (32,11):
        raise ValueError('original endpoint lower image shape differs')
    coefficient = qrow['pure_lower8_exact_coefficient']
    cn,cd = parse(coefficient['numerator']),parse(coefficient['denominator'])
    # This is minus the kernel actual self/child coefficient.
    desired_num = {(7,4):1,(9,4):-1}
    desired_den = times({(4,2):1,(0,0):-1},{(6,4):1,(0,0):-1})
    if times(cn,desired_den) != times(desired_num,cd):
        raise ValueError('original source-row coefficient differs from minus lambda')
    tail_rows = []
    for t in range(4):
        row6,row10 = A['entries'][20+t],A['entries'][28+t]
        if [i for i,f in enumerate(row6) if f['numerator']] != [6]:
            raise ValueError('actual lower self endpoint support differs')
        if [i for i,f in enumerate(row10) if f['numerator']] != [10]:
            raise ValueError('actual lower true-child endpoint support differs')
        if row6[6] != row10[10]:
            raise ValueError('actual self/child endpoint raw fraction pairs differ')
        tail_rows.append(dict(tail=t,actual_lower32_self_row=20+t,actual_lower32_child_row=28+t,
                              born3_lower11_self_column=6,born3_lower11_true_child_column=10,
                              identical_original_endpoint_fraction4=row6[6]))
    tail3 = tail_rows[3]['identical_original_endpoint_fraction4']
    tn,td = scalar4(tail3['numerator']),scalar4(tail3['denominator'])
    factored_num = {(1,0):1,(3,2):-1}
    factored_den = times({(2,0):1,(0,0):-1},{(2,2):1,(0,0):1})
    if times(tn,factored_den) != times(factored_num,td):
        raise ValueError('actual endpoint tail3 differs from the existing nonzero gauge')
    # Unlike a finite fiber value, these are exact integer product identities.
    if tn != factored_num or td != factored_den:
        raise ValueError('original tail3 pair differs from its literal canceled form')
    result = dict(schema='actual.lower.first.born3.lower.source.recipe.v1',variables=['v','N'],sources=pins,
        original_endpoint_key='endpoint_lower32_to_born3_lower11',original_endpoint_variables=['v','N','X2','X3'],
        original_endpoint_rows=tail_rows,exact_original_raw_tail_pair_equalities=4,
        zero_row_coefficient2=dict(numerator=coefficient['numerator'],denominator=coefficient['denominator']),
        exact_coefficient_equals_minus_actual_child_lambda=True,
        canonical_zero_row11_sparse=[[6,dict(numerator=[[[0,0],'1','1']],denominator=[[[0,0],'1','1']])],
                                     [10,dict(numerator=coefficient['numerator'],denominator=coefficient['denominator'])]],
        tail3_fraction2=dict(numerator=records(tn),denominator=records(td)),
        tail3_signed_numerator_factors=[-1,records({(1,0):1}),records({(2,2):1,(0,0):-1})],
        tail3_denominator_factors=[records({(2,0):1,(0,0):-1}),records({(2,2):1,(0,0):1})],
        natural_index_guard_atoms=[dict(name='v',polynomial=records({(1,0):1}),exponent_at_N_vn='v'),
            dict(name='v2minus1',polynomial=records({(2,0):1,(0,0):-1}),exponent_at_N_vn='v^2-1'),
            dict(name='v2N2minus1',polynomial=records({(2,2):1,(0,0):-1}),exponent_at_N_vn='v^(2*n+2)-1'),
            dict(name='v2N2plus1',polynomial=records({(2,2):1,(0,0):1}),exponent_at_N_vn='v^(2*n+2)+1'),
            dict(name='v4N2minus1',polynomial=records({(4,2):1,(0,0):-1}),exponent_at_N_vn='v^(2*n+4)-1'),
            dict(name='v6N4minus1',polynomial=records({(6,4):1,(0,0):-1}),exponent_at_N_vn='v^(4*n+6)-1')],
        source_derivation=['LowerFirstSource811.actual_lower_family_self_child at k3=n',
            'ThirdEndpointBinding811.actual_lower32, equivalently actual_source_component for tail3 at k2=0',
            'Cancel the existing nonzero weightedTail3(v,n,0); retain born3 affine15 child10'],
        actual_scope='Field+QGeneric v; all natural n, actual born3Source(v,n,0), including n=0',
        original_born3_selected_affine_coordinates=[0,1,2,4,5,6,7,8,10,11,15],
        full1319_block_start=1297,full1319_nonzero_columns=[1303,1307],source_blocks=[1068,174,55,11,11],
        generic_integer_coefficient_replay_complete=True,kernel_new_born3_lower_source_binding_complete=False,
        finite_field_rank_gain_test_complete=False,independent_source_zero_premise=False,
        unchanged_raw_operator_sha256='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
        raw_target_divided=False,ann_all_proved=False)
    destination=OUT/'actual_lower_first_born3_lower_source_recipe.json'
    if destination.exists():
        if json.loads(destination.read_text()) != result:
            raise ValueError('preserve immutable born3 lower source recipe')
    else:
        destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(origin(destination)),flush=True)


if __name__ == '__main__':
    main()
