"""Correctness smoke checks through 5_2; no timing benchmark or annihilation."""
import argparse
import gzip
import hashlib
import json
import sys
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--architecture', choices=('x86_64', 'arm64'), default='x86_64')
    args = parser.parse_args()
    root = args.repository.resolve()
    sys.path[:0] = [str(root/'twobridge'), str(root/'skein')]
    from sage.all import Knot, LaurentPolynomialRing, ZZ
    import snappy
    import modjones as mj
    import recoupling as exact
    from validate_environment import main as runtime_check
    runtime_check(args.architecture)
    results = []
    inputs = {}
    ring = LaurentPolynomialRing(ZZ, 'q')

    def record(data):
        results.append(data)
        print(json.dumps(data, sort_keys=True), flush=True)

    for name in ('3_1', '4_1', '5_1', '5_2'):
        path = root/'out'/f'{name}_cjones.json'
        raw = path.read_bytes()
        inputs[str(path.relative_to(root))] = hashlib.sha256(raw).hexdigest()
        stored = json.loads(raw)
        word, strands, route = stored['word'], stored['strands'], stored['route']
        if name == '5_1':
            word, strands, route = [1]*5, 2, 'markov'
        exterior = snappy.Link(name).exterior()
        assert exterior.num_cusps() == 1
        peripheral = exterior.fundamental_group().peripheral_curves()
        assert len(peripheral) == 1 and all(peripheral[0])
        # SnapPy's diagram is independent of the stored evaluator presentation.
        reference_knot = Knot([[int(edge)+1 for edge in crossing]
                               for crossing in snappy.Link(name).PD_code()])
        orientation = {}
        for colour in (2, 3, 4):
            ref = {int(e): int(c) for e, c in ring(ring.fraction_field()(stored['values'][str(colour)]['J_normalised_q'])).dict().items()}
            mirror = {-e: c for e, c in ref.items()}
            n = colour-1
            wr = sum(1 if x > 0 else -1 for x in word) if route == 'markov' else mj.plat_writhe(word, strands)
            closure = exact.markov_closure(word, strands, n) if route == 'markov' else exact.plat_closure(word, strands, n)
            polynomial = exact.to_laurent((-1)**n * closure * exact.framing_factor(n, wr) / exact.qint(colour))
            assert all(int(e) % 4 == 0 for e in polynomial.dict())
            calculated = {-int(e)//4: int(c) for e, c in polynomial.dict().items()}
            assert calculated == ref, (name, colour, 'exact skein mismatch')
            lo, hi = mj.le_window_q(*mj.first_window_a(word, strands, route, n, wr))
            modular = mj.coloured_jones_mod(word, strands, n, route, mj.PRIMES[:2], lo, hi)
            assert modular is not None and modular[0] == ref, (name, colour, 'modular skein mismatch')
            sage = {int(e): int(c) for e, c in ring(reference_knot.colored_jones_polynomial(colour)).dict().items()}
            assert sage in (ref, mirror), (name, colour, 'Sage mismatch')
            chirality = 'same' if sage == ref else 'mirror'
            if name in orientation:
                assert chirality == orientation[name]
            orientation[name] = chirality
            record({'knot': name, 'colour': colour, 'exact_skein_matches_stored': True,
                    'modular_skein_matches_stored': True, 'independent_sage_matches': chirality,
                    'snappy_peripheral_curves': True})

    import prepare_shared as preparation
    import u_laurent_engine as laurent
    from skein_store import Store
    import tempfile
    path = root/'research/burden_expanded_52_20261015/final.json.gz'
    raw = path.read_bytes()
    inputs[str(path.relative_to(root))] = hashlib.sha256(raw).hexdigest()
    rows = json.loads(gzip.decompress(raw))['records']
    with tempfile.TemporaryDirectory() as temp:
        store = Store(Path(temp)/'smoke.sqlite')
        for row in rows:
            # Current default preparation kernel: sharing and compact boundaries.
            value, stats = preparation.evaluate(row['selected_spec'], store)
            assert laurent.encode(value) == row['polynomial'], (row['diagram'], row['core_power'])
            again, _ = preparation.evaluate(row['selected_spec'], store)
            assert again == value
            record({'knot': '5_2', 'assembled_diagram': row['diagram'],
                    'core_power': row['core_power'], 'matches_stored_polynomial': True,
                    'cached_recovery_matches': True})
    result = {'schema': 'jonesrec-local-container-smoke-v1', 'passed': True,
              'benchmarks_started': False, 'annihilation_started': False,
              'architecture': args.architecture,
              'input_sha256': inputs,
              'source_sha256': {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for directory in ('twobridge', 'skein', 'deployment/aws_sage')
                                for p in sorted((root/directory).glob('*.py'))},
              'checks': results}
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    with args.receipt.open('x') as output:
        json.dump(result, output, indent=2, sort_keys=True)
        output.write('\n')
    print('ALL_SMALL_KNOT_CHECKS_PASSED', flush=True)


if __name__ == '__main__':
    main()
