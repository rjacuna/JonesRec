"""Independent integer replay of a finite-field raw-target closure witness.

This verifies exported vector identities modulo p. It cannot upgrade a single
specialization to a rational identity or prove source rows vanish for all n.
"""
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'


def replay(data):
    p, size = data['prime'], data['ambient_dimension']
    if p != 1000003 or size != 1319 or len(data['raw_rows']) != 16:
        raise ValueError('unexpected frozen source layout')
    def dense(sparse):
        out = [0] * size
        indices = set()
        for j, x in sparse:
            if j in indices or not 0 <= j < size or not 0 < x < p:
                raise ValueError('invalid sparse coefficient')
            indices.add(j); out[j] = x
        return out
    raw = [dense(r) for r in data['raw_rows']]
    source = [dense(r) for r in data['source_basis_rows']]
    if len(data['target_weights']) != 7 or len(data['source_weights']) != 7:
        raise ValueError('expected seven dependency rows')
    for i, (target_weights, source_weights) in enumerate(zip(data['target_weights'], data['source_weights'])):
        if len(target_weights) != 9:
            raise ValueError('expected nine original target weights')
        result = [0] * size
        for w, row in zip(target_weights, raw[:9]):
            for j, a in enumerate(row): result[j] += w * a
        seen = set()
        for k, w in source_weights:
            if k in seen or not 0 <= k < len(source) or not 0 < w < p:
                raise ValueError('invalid source weight')
            seen.add(k)
            for j, a in enumerate(source[k]): result[j] += w * a
        if any((a-b) % p for a, b in zip(result, raw[9+i])):
            return False
    return True


def main():
    path = OUT/'actual_raw9_closure_witness_n2_portable.json'
    report = json.loads((OUT/'actual_raw9_closure_witness_n2.json').read_text())
    sha = hashlib.sha256(path.read_bytes()).hexdigest()
    if sha != report['portable_artifact']['sha256']:
        raise ValueError('portable witness hash differs')
    data = json.loads(path.read_text())
    if not replay(data): raise ArithmeticError('literal dependency replay failed')
    mutations = []
    for i in range(7):
        changed = copy.deepcopy(data)
        changed['target_weights'][i][0] = (changed['target_weights'][i][0]+1) % data['prime']
        if replay(changed): raise ArithmeticError('target weight mutation accepted')
        mutations.append('target_weight_'+str(i))
        changed = copy.deepcopy(data)
        changed['source_weights'][i][0][1] = (changed['source_weights'][i][0][1]+1) % data['prime']
        if replay(changed): raise ArithmeticError('source weight mutation accepted')
        mutations.append('source_weight_'+str(i))
    result = dict(status='independent_integer_replay_passed', coordinate_equalities=7*1319,
        mutation_rejections=mutations, input_sha256=sha, prime=data['prime'],
        characteristic_zero=False, generic_closure_proved=False, ann_all_proved=False)
    destination = OUT/'actual_raw9_closure_witness_n2_independent_readback.json'
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__': main()
