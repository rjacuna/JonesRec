"""Classify immutable offset1 zero-flux coordinate recipes, retaining all terms.

Equality here is untrusted exact rational-field computation. Lean still must
bind each original input and prove every class identity with original guards.
"""
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from streaming_sage_pickle import load
from tensor174_rational_matrix_action import Tensor174RowAction


def main():
    start = time.perf_counter()
    out = ROOT/'out/holonomic_source/parallel_811'
    destination = out/'actual_physical_offset1_coordinate_classes.json'
    if destination.exists():
        raise FileExistsError('preserve completed class survey')
    pins = [(out/'actual_raw9_parameter_fiber_char0_v_N.sobj',
             'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930'),
            (out/'actual_raw9_physical_pullback_char0_offset1.sobj',
             'f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165')]
    for p, h in pins:
        if hashlib.sha256(p.read_bytes()).hexdigest() != h:
            raise ArithmeticError('immutable source changed')
    cache, saved = [load(str(p)) for p, _ in pins]
    f = cache['fiber_fields']
    K = f['K']
    action = Tensor174RowAction(K, f['M'])
    action.bind_source()
    G = action.G
    flux = saved['recipe']['original_third_flux174']
    if len(flux) != 174 or any(flux):
        raise ArithmeticError('zero-flux shortcut is not valid')
    inputs = saved['recipe']['original_new_third_row174']
    coeff = saved['row']
    shapes = [f['shapes'][k] for k in [0, 1, 2, 3, 4, 6]]
    active_frame = [(offset, key, shape, i) for offset, key, shape in
                    [(1044, 'frame_old', 5), (1056, 'future_old', 7)]
                    for i in range(12) if coeff[offset+i]]
    def flat(x):
        return action.to_flat(K(x))
    groups, recipes = {}, []
    for j in range(174):
        raw_coeff = tuple(flat(coeff[174*k+j]) for k in range(6))
        frame_coeff = tuple(flat(coeff[offset+i]) for offset, key, shape, i in active_frame)
        frame_entries = tuple(flat(f[key][i, j]) for offset, key, shape, i in active_frame)
        input_value = flat(inputs[j])
        signature = (input_value, raw_coeff, frame_coeff, frame_entries)
        value = sum((raw_coeff[k]*flat(shapes[k]) for k in range(6)), G(0))
        value += sum((frame_coeff[k]*frame_entries[k]*flat(f['shapes'][entry[2]])
                      for k, entry in enumerate(active_frame)), G(0))
        if input_value != value:
            raise ArithmeticError('actual coordinate reduction failed')
        if input_value == value + 1:
            raise ArithmeticError('coefficient mutation escaped')
        if signature not in groups:
            groups[signature] = len(recipes)
            recipes.append({'representative': j, 'coordinates': [],
                            'input_zero': not bool(input_value),
                            'weighted_coefficients_all_zero': not any(raw_coeff+frame_coeff),
                            'input_literal': str(input_value),
                            'coefficient_literals': [str(x) for x in raw_coeff],
                            'frame_entry_literals': [str(x) for x in frame_entries]})
        recipes[groups[signature]]['coordinates'].append(j)
    destination.write_text(json.dumps({'schema':'811.offset1.coordinate.classes.v1',
        'inputs':[{'path':str(p),'sha256':h} for p,h in pins],
        'coordinates':174,'zero_flux_entries_checked':174,
        'active_frame_terms':[{'offset':o,'matrix':k,'shape':s,'row':i}
                              for o,k,s,i in active_frame],
        'classes':recipes,'exact_coordinate_replays':174,'coefficient_mutations_rejected':174,
        'kernel_bindings_checked':False,'full_source_transport_proved':False,
        'ann_all_proved':False,'seconds':time.perf_counter()-start},indent=2)+'\n')
    print(json.dumps({'classes':len(recipes),'class_sizes':[len(r['coordinates']) for r in recipes],
                      'zero_classes':[r['representative'] for r in recipes if r['weighted_coefficients_all_zero']],
                      'active_frame_terms':len(active_frame),'seconds':time.perf_counter()-start}),flush=True)


if __name__ == '__main__':
    main()
