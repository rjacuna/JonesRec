"""Bound existing offset-one scalar primitives to the shared closure interface.

Exact integer-polynomial arithmetic is replayed without Sage. Only original
coordinate zero currently has this module's actual finite-source transport
proof; complete physical_source_reduce remains disabled. Original174 and
Born11 coordinates are not interchangeable with output-moment offsets.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
sys.path.insert(0, str(ROOT/'aj/bench'))
from check_physical_reduction_dag import replay

PRIMITIVES = {
    ('original', 0): ('reduction_dag_coordinate0', '6b2bb84819a9c8d85215ba0f0f996a1ee8407372f835417f52b056a14797bb01'),
    ('original', 1): ('reduction_dag_coordinate1', None),
    ('born_interior', 0): ('born_interior_dag_coordinate0', 'b394255411acc1100850a5b5b55e196688606b9cf2e3ea57753401bdc3bd752e'),
    ('born_upper', 0): ('born_upper_dag_coordinate0', 'c5ed703b5886ee55c03c9ad9c201352ba643f8f9b7d0222fe512bb87efa55d14'),
    ('born_lower', 0): ('born_lower_dag_coordinate0', 'f1d6d53394097aaf30506b60fb2ef41c916786d97212c4c9e1183d54edc248d1'),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class IncompleteSourceReduction(Exception):
    pass


class OffsetOneBackend:
    def __init__(self):
        self.checked = {}
        receipt = ROOT/'out/qholo/skein_811_physical_offset1_coordinates01_root_checkpoint.json'
        digest = sha(receipt)
        if digest != 'ae583f771d37243096b6b99360bda2d8abc88d251101973ce0fd9410698e9abd':
            raise ArithmeticError('checked source receipt changed')
        self.source_receipt = dict(path=str(receipt.relative_to(ROOT)), sha256=digest)
        self.source_proofs = {}
        for record in json.loads(receipt.read_text())['records']:
            coordinate = record['actual_source_coordinate']
            if type(coordinate) is not int or coordinate not in [0,1]:
                raise ArithmeticError('checked source scope changed')
            module = record['module'].replace('.', '/')
            source = ROOT/'lean'/f'{module}.lean'
            olean = ROOT/'lean/.lake/build/lib/lean'/f'{module}.olean'
            if sha(source) != record['source_sha256'] or sha(olean) != record['olean_sha256']:
                raise ArithmeticError('source proof receipt no longer matches source/olean')
            if record['guard_status']['state'] != 'finished' or record['output_moment_offsets'] != [coordinate,174+coordinate]:
                raise ArithmeticError('unverified or wrong moment scope')
            self.source_proofs[coordinate] = record


    def replay_coordinate(self, family, coordinate):
        if type(coordinate) is not int or (family, coordinate) not in PRIMITIVES:
            raise IncompleteSourceReduction('No retained scalar primitive for this family/coordinate')
        key = family, coordinate
        if key not in self.checked:
            name, expected = PRIMITIVES[key]
            path = OUT/f'actual_physical_offset1_{name}.json'
            reference = json.loads((OUT/f'actual_physical_offset1_{name}_integer_replay.json').read_text())
            digest = sha(path)
            if digest != reference['artifact_sha256'] or expected is not None and digest != expected:
                raise ArithmeticError('immutable primitive changed')
            data = json.loads(path.read_text())
            scope = data['report']
            if scope['physical_offset'] != 1 or scope['coordinate'] != coordinate:
                raise ArithmeticError('primitive scope changed')
            if family != 'original' and scope['kind'] != family[5:]:
                raise ArithmeticError('Born stratum changed')
            checked = replay(data)
            self.checked[key] = dict(path=str(path.relative_to(ROOT)), sha256=digest,
                family=family, coordinate=coordinate, exact_arithmetic=checked,
                source_transport_has_pinned_kernel_receipt=(family == 'original' and coordinate in self.source_proofs),
                source_receipt=(self.source_receipt if family == 'original' else None),
                transport_theorem=(f'JonesRec.Skein.K811PhysicalOffset1Coordinate{coordinate}.actual_old_box_reduction'
                    if family == 'original' and coordinate in self.source_proofs else None),
                actual_guard_domain='Transcendental(Q,v); N=v^n,Z=v^(2*k)',
                original_reachable_leaf_denominators_retained=True)
        return self.checked[key]

    def source_reduce(self, physical_offset):
        # Fail closed rather than promoting five arithmetic blocks to a full map.
        if type(physical_offset) is not int or physical_offset != 1:
            raise IncompleteSourceReduction('No complete reduction at this offset')
        raise IncompleteSourceReduction('Full original174/Born11/face finite-source semantics not supplied')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, default=OUT/'skein_811_offset1_backend.json')
    args = ap.parse_args()
    if args.output.exists():
        raise ValueError('preserve immutable backend report')
    started = time.perf_counter()
    backend = OffsetOneBackend()
    entries = [backend.replay_coordinate(*key) for key in PRIMITIVES]
    for value in [1, 2, True]:
        try:
            backend.source_reduce(value)
        except IncompleteSourceReduction:
            pass
        else:
            raise ArithmeticError('incomplete full map was accepted')
    proof = ROOT/'lean/JonesRec/Skein/K811PhysicalOffset1Coordinate0.lean'
    report = dict(schema='811.shared22.offset1.partial.source.backend.v1',
        arithmetic_blocks=entries, actual_finite_source_transport_coordinates=[0,1],
        checked_source_receipt=backend.source_receipt,
        actual_sources=['ThirdCoupledSource811.actualCoupled174(v,n,k3)[0]',
                        'ThirdCoupledSource811.actualCoupled174(v,n,k3)[1]'],
        original_input='PhysicalFirstLiteral811.numerator0_1/denominator0_1',
        output_moment_blocks={0:[0,174],1:[1,175]}, each_moment_pair_uses_same_coupled_slot=True,
        outer_box='k3 in range(n+1), including k3=n',
        source_transport_proof=dict(path=str(proof.relative_to(ROOT)), sha256=sha(proof)),
        full_source_reduce_enabled=False, incomplete_step_rejections=3,
        arithmetic_original174_missing_coordinates=list(range(2,174)),
        finite_source_transport_missing_original_coordinates=list(range(2,174)),
        born11_missing_coordinates=list(range(1,11)),
        all_face_source_semantics_supplied=False, chart_coefficients_supplied=False,
        new_physical_offset_created=False, ann_all_proved=False,
        seconds=time.perf_counter()-started)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(schema=report['schema'], scalar_blocks=len(entries),
        actual_source_transport_coordinates=[0,1], full_source_reduce_enabled=False,
        seconds=report['seconds'])))


if __name__ == '__main__':
    main()
