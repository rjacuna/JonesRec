"""Produce immutable p811 table proposals; run through memory_guard with Sage.

This only prepares untrusted data and Lean source. Each generated module
must separately pass its guarded kernel build before being used as evidence.
"""
import argparse
import json
from pathlib import Path

from plat_table_certificate_data import propose
from plat_table_certificate_export import export


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--colors', nargs='+', type=int, required=True)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    presentation = dict(strands=4, word=[2, 2, -1, 2, 2, -1, -1, 2],
                        bottom_plan=[0, 0], top_plan=[0, 0], writhe=4)
    if len(set(args.colors)) != len(args.colors) or any(not 0 <= n <= 12 for n in args.colors):
        raise ValueError('expected distinct colors in 0..12')
    destinations = [(n, args.root / 'out/mincert' / f'8_11_jones113_color{n}_table_proposal.json',
                     args.root / 'lean/JonesRec/Ore/Check/K811' / f'Jones113Color{n}Table.lean')
                    for n in args.colors]
    # Reject accidental replacement before starting any work.
    if any(data.exists() or source.exists() for _, data, source in destinations):
        raise ValueError('preserve existing proposals and source; select only new colors')
    for n, data, source in destinations:
        result = propose(presentation, 113, 12, n)
        with data.open('x') as stream:
            json.dump(result, stream, indent=2)
            stream.write('\n')
        export(data, source)
        print(json.dumps(dict(color=n, paths=len(result['paths']),
                              normalized=result['normalized'], kernel_checked=False)), flush=True)


if __name__ == '__main__':
    main()
