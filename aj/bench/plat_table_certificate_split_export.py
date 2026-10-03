"""Split the unchanged table obligations into independent Lean modules.

Uses the existing validated exporter as the source of every definition and
proof. No producer equality becomes a premise, and completed files are never
overwritten. Each transition can be checked in a fresh guarded compiler.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from plat_table_certificate_export import export


def export_split(data, destination):
    data, destination = Path(data), Path(destination)
    if destination.exists():
        raise ValueError('preserve existing split certificate')
    n = json.loads(data.read_text())['color']
    with TemporaryDirectory() as temporary:
        source = Path(temporary) / 'Original.lean'
        export(data, source)
        lines = source.read_text().splitlines()
    namespace = f'JonesRec.Ore.Check.K811.Jones113.Color{n}Table'
    module = f'JonesRec.Ore.Check.K811.Jones113Color{n}Split'
    prefix = [f'namespace {namespace}', 'open JonesRec.Engine.Plat',
              'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000']
    end = [f'end {namespace}', '']
    starts = {name: next(i for i, line in enumerate(lines)
                         if line.startswith(f'theorem {name} '))
              for name in ['initial'] + [f'transition{i}' for i in range(8)] +
              ['replay', f'engine_color{n}']}
    destination.mkdir(parents=True)
    records = []

    def write(name, imports, body, audited):
        path = destination / f'{name}.lean'
        content = imports + prefix + body + [f'#print axioms {t}' for t in audited] + end
        path.write_text('\n'.join(content))
        records.append(dict(module=f'{module}.{name}', source=str(path),
                            audited_theorems=[f'{namespace}.{t}' for t in audited]))

    tables = [line for line in lines if line.startswith('def table')]
    assert len(tables) == 9
    write('Data', lines[:2], tables, [])
    write('Initial', [f'import {module}.Data'],
          lines[starts['initial']:starts['transition0']], ['initial'])
    for i in range(8):
        stop = starts[f'transition{i+1}'] if i < 7 else starts['replay']
        write(f'Step{i}', [f'import {module}.Data'],
              lines[starts[f'transition{i}']:stop], [f'transition{i}'])
    body = lines[starts['replay']:]
    body = [line for line in body if not line.startswith('#print axioms ') and
            not line.startswith('end ') and line]
    write('Actual', [f'import {module}.Initial'] +
          [f'import {module}.Step{i}' for i in range(8)], body,
          ['replay', f'engine_color{n}'])
    manifest = dict(color=n, records=records, kernel_checked=False, ann_all_proved=False)
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    return manifest


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    export_split(args.data, args.destination)
