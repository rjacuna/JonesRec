"""Retain a shared 22-step raw-target closure circuit without expanding readouts.

This is a structural producer plus a separate frozen-fiber replay. Unresolved
chart coefficients and source reductions are literal holes, never zero premises.
No new physical pullback is computed. Run through aj/memory_guard.py.
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import random
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
CACHE_SHA = 'e6388f57bb039611deee4ca910b02c173cc7c11f5bca3ad00da5ce51dc5d2930'


def pin(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            digest.update(block)
    return dict(path=str(path.relative_to(ROOT)), sha256=digest.hexdigest(), bytes=path.stat().st_size)


class Circuit:
    def __init__(self):
        self.nodes = []
        self.cache = {}

    def node(self, op, **fields):
        payload = dict(op=op, **fields)
        key = json.dumps(payload, sort_keys=True, separators=(',', ':'))
        if key not in self.cache:
            self.cache[key] = len(self.nodes)
            self.nodes.append(payload)
        return self.cache[key]


def replay_fiber(fixture):
    p = fixture['prime']
    rows = [dict(row) for row in fixture['raw_rows']]
    bank = [dict(row) for row in fixture['source_basis_rows']]
    dimension = fixture['ambient_dimension']
    if len(bank) != 384 or len(rows) != 16:
        raise ArithmeticError('unexpected frozen fiber layout')
    checks = 0
    mutations = 0
    def residual(k, coordinate, a, ell, target_increment=0):
        value = rows[9+k].get(coordinate, 0) + target_increment
        value -= sum(x*rows[i].get(coordinate, 0) for i, x in enumerate(a))
        value -= sum(x*bank[i].get(coordinate, 0) for i, x in ell)
        return value % p
    for k, (a, ell) in enumerate(zip(fixture['target_weights'], fixture['source_weights'])):
        for coordinate in range(dimension):
            if residual(k, coordinate, a, ell):
                raise ArithmeticError('frozen closure fails')
            checks += 1
        for i, x in enumerate(a):
            coordinate = next((j for j, z in rows[i].items() if z % p), None)
            if coordinate is not None:
                changed = list(a)
                changed[i] += 1
                if not residual(k, coordinate, changed, ell):
                    raise ArithmeticError('target coefficient mutation escaped')
                mutations += 1
                break
        if not residual(k, 0, a, ell, target_increment=1):
            raise ArithmeticError('output mutation escaped')
        mutations += 1
    return dict(coordinate_checks=checks, rejected_mutations=mutations,
                prime=p, v=fixture['v'], N_color=fixture['n'], source_bank_rows=384,
                characteristic_zero=False, source_bank_is_generic239=False)


def grouping_replay():
    # Independent scalar model tests convolution indexing, not geometry.
    rng = random.Random(81122)
    p = 1000003
    for _ in range(32):
        c = [rng.randrange(p) for _ in range(10)]
        weights = [[rng.randrange(p) for _ in range(14)] for _ in range(10)]
        readouts = [rng.randrange(p) for _ in range(23)]
        expanded = sum(c[i]*weights[i][d]*readouts[i+d] for i in range(10) for d in range(14)) % p
        grouped = sum(readouts[j]*sum(c[i]*weights[i][j-i] for i in range(10)
                      if 0 <= j-i < 14) for j in range(23)) % p
        if expanded != grouped:
            raise ArithmeticError('shared convolution indexing fails')
    return 32


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, default=OUT/'skein_811_shared22_closure_circuit.json')
    args = ap.parse_args()
    if args.output.exists():
        raise ValueError('preserve immutable circuit; choose a fresh output')
    started = time.perf_counter()
    rawpath = ROOT/'out/qholo/8_11_ahat.json'
    rawpin = pin(rawpath)
    if rawpin['sha256'] != RAW_SHA:
        raise ArithmeticError('raw target changed')
    cachepin = pin(OUT/'actual_raw9_parameter_fiber_char0_v_N.sobj')
    if cachepin['sha256'] != CACHE_SHA:
        raise ArithmeticError('source primitive cache changed')
    literal = json.loads(rawpath.read_text())['coefficients']
    # Disjoint raw coefficient blocks, stored once and referenced after shifts.
    groups = [[] for _ in range(14)]
    for d, q_degree, q_exponent, coefficient in literal:
        groups[d].append((q_degree, q_exponent, coefficient))
    profiles = []
    for i in range(10):
        profiles.append([dict(offset=i, order=d, terms=len(group),
            v_min=min(-2*e-2*i*j for j, e, c in group),
            v_max=max(-2*e-2*i*j for j, e, c in group),
            N_min=min(-2*j for j, e, c in group),
            N_max=max(-2*j for j, e, c in group)) for d, group in enumerate(groups)])
    dag = Circuit()
    source = dag.node('immutable_source_recipe', input=cachepin,
        semantics='actual source174=core87 tensor shared2leaf; Born11 solve; two faces; frame/future shapes',
        source_relation_kernel_complete=False)
    w = [dag.node('basis_row', dimension=1319, coordinate=0)]
    available = []
    missing = []
    for step in range(1, 23):
        shard = OUT/f'actual_raw9_physical_pullback_char0_offset{step}_sharded/manifest.json'
        saved = OUT/f'actual_raw9_physical_pullback_char0_offset{step}.sobj'
        checkpoint = None
        if shard.exists():
            checkpoint = pin(shard)
            report = json.loads(shard.read_text())['report']['output_report']
            if report['physical_offset'] != step or report['coefficient_field'] != 'QQ(v,N)':
                raise ArithmeticError('sharded checkpoint scope changed')
        elif saved.exists():
            reportpath = saved.with_suffix('.json')
            report = json.loads(reportpath.read_text())
            if report['physical_offset'] != step:
                raise ArithmeticError('saved checkpoint scope changed')
            checkpoint = pin(saved)
        (available if checkpoint else missing).append(step)
        shifted = dag.node('shift_parameter', input=w[-1], variable='N', substitution='v*N')
        w.append(dag.node('physical_source_reduce', input=shifted, recipe=source,
            physical_offset=step, retained_checkpoint=checkpoint,
            exact_local_reduction_kernel_bound=False,
            semantics='reduce shifted source readout using retained flux/Born11/two-face recipe'))
    c = [dag.node('unresolved_chart_coefficient', name=f'-a_{i}', chart='QQ(v,N) closure') for i in range(9)]
    c.append(dag.node('integer', value=1))
    target_blocks = []
    for d in range(14):
        target_blocks.append(dag.node('raw_coefficient_block', input=rawpin, order=d,
            interpretation='q^e Q^j maps to v^(-2e) N^(-2j)', literal_terms=len(groups[d])))
    contributions = [[] for _ in range(23)]
    for i in range(10):
        for d in range(14):
            weight = dag.node('shift_parameter', input=target_blocks[d], variable='N',
                substitution=f'v^{i}*N')
            contributions[i+d].append(dag.node('scalar_mul', left=c[i], right=weight))
    summands = []
    for j in range(23):
        coefficient = dag.node('scalar_sum', inputs=contributions[j])
        summands.append(dag.node('row_scale', coefficient=coefficient, row=w[j]))
    target = dag.node('row_sum', inputs=summands)
    bank = dag.node('unresolved_source_bank', rows=239, dimension=1319,
        identity='current generic bank; not the frozen384 sampled bank')
    ell = dag.node('unresolved_chart_vector', name='ell', length=239, chart='QQ(v,N) closure')
    source_combination = dag.node('source_row_combination', bank=bank, coefficients=ell)
    output = dag.node('row_sub', left=target, right=source_combination)
    fixturepath = OUT/'actual_raw9_closure_witness_n2_portable.json'
    fixture = json.loads(fixturepath.read_text())
    if fixture['raw_operator_sha256'] != RAW_SHA:
        raise ArithmeticError('frozen fixture raw target changed')
    report = dict(schema='811.shared22.closure.circuit.v1', raw_operator=rawpin,
        source_primitives=cachepin, frozen_fiber=pin(fixturepath), raw_literal_terms=len(literal),
        nodes=len(dag.nodes), raw_blocks=14, raw_shifted_blocks=140, shared_physical_readouts=23,
        physical_reductions=22, naive_independent_target_pullback_steps=sum(i+d for i in range(10) for d in range(14)),
        available_char0_offsets=available, missing_char0_offsets=missing,
        unresolved_chart_coefficients=9, unresolved_chart_source_weights=239,
        local_reductions_kernel_complete=False, generic_identity_replayed=False,
        generic_support_width_bound=None, last_singular_index_bound=None,
        bound_unavailable_reason='Actual nonzero char0 chart and its denominator/support data have not been supplied.',
        initial_residual_budget_if_no_singular_indices=dict(residual_colors=list(range(9)), Jones_colors=list(range(22))),
        initial_budget_if_last_singular_index_B='residual 0..B+9 (B+10 values), Jones 0..B+22',
        grouping_model_checks=grouping_replay(), frozen_fiber_replay=replay_fiber(fixture),
        new_physical_offset_created=False, kernel_checked=False, ann_all_proved=False,
        seconds=time.perf_counter()-started)
    payload = dict(report=report, nodes=dag.nodes, output=output, raw_weight_exact_support_profiles=profiles,
        obligations=['Supply actual char0 chart a_i and ell; prove nonzero leading chart/denominator guards.',
            'Replay every local physical source reduction and source relation, preserving parameter shifts.',
            'Prove circuit output zero over QQ(v,N); fixed-fiber zero is insufficient.',
            'Check actual residual initial windows, not merely the underlying Jones prefix.',
            'If using quotient propagation, separately prove B(vN) Phi(N)=T(N) B(N).'])
    args.output.write_text(json.dumps(payload, indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
