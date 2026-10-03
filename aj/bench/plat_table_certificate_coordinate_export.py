"""Refine table transitions into independent kernel-checked coordinates.

Imports preserved, already checked table data and initial state. Every
coordinate is computed from the original letterPlain operation. Assembly
checks that the proposed path list is exactly the actual paths list.
"""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from plat_table_certificate_export import export


def export_coordinates(data_path, destination):
    data_path, destination = Path(data_path), Path(destination)
    if destination.exists():
        raise ValueError('preserve existing certificate')
    # Retain all validation performed by the original exporter.
    with TemporaryDirectory() as temporary:
        original = Path(temporary) / 'Original.lean'
        export(data_path, original)
        original_lines = original.read_text().splitlines()
    data = json.loads(data_path.read_text())
    n = data['color']
    namespace = f'JonesRec.Ore.Check.K811.Jones113.Color{n}Table'
    module = f'JonesRec.Ore.Check.K811.Jones113Color{n}Coordinates'
    base = f'JonesRec.Ore.Check.K811.Jones113Color{n}Split'
    destination.mkdir(parents=True)
    records = []

    def write(name, imports, body, theorems):
        source = destination / f'{name}.lean'
        source.write_text('\n'.join(imports + [f'namespace {namespace}',
            'open JonesRec.Engine.Plat', 'set_option maxHeartbeats 0',
            'set_option maxRecDepth 100000'] + body +
            [f'#print axioms {t}' for t in theorems] + [f'end {namespace}', '']))
        records.append(dict(module=f'{module}.{name}', source=str(source),
            audited_theorems=[f'{namespace}.{t}' for t in theorems]))

    for i, letter in enumerate(data['presentation']['word']):
        names = []
        expressions = []
        for j, (path, value) in enumerate(zip(data['paths'], data['states'][i + 1])):
            path_literal = '[' + ','.join(map(str, path)) + ']'
            expression = (f'letterPlain (12 : ZMod 113) {n} '
                f'(paths {n} (2 * PlatSources.p811.b)) (listLook table{i}) '
                f'({letter} : ℤ) {path_literal}')
            theorem = f'transition{i}_coordinate{j}'
            name = f'Step{i}Coordinate{j}'
            write(name, [f'import {base}.Data'],
                [f'theorem {theorem} : {expression} = {value} := by',
                 '  decide +kernel'], [theorem])
            names.append((name, theorem))
            expressions.append(f'({path_literal}, {expression})')
        theorem = f'transition{i}'
        write(f'Step{i}', [f'import {module}.{name}' for name, _ in names],
            [f'theorem {theorem} : stepList (12 : ZMod 113) {n}',
             f'    (paths {n} (2 * PlatSources.p811.b)) table{i} ({letter} : ℤ) = table{i+1} := by',
             '  change [' + ', '.join(expressions) + f'] = table{i+1}',
             '  rw [' + ', '.join(t for _, t in names) + ']', '  rfl'], [theorem])
    start = next(j for j, line in enumerate(original_lines) if line.startswith('theorem replay '))
    body = [line for line in original_lines[start:] if line and
            not line.startswith('#print axioms ') and not line.startswith('end ')]
    write('Actual', [f'import {base}.Initial'] +
          [f'import {module}.Step{i}' for i in range(8)], body,
          ['replay', f'engine_color{n}'])
    manifest = dict(color=n, records=records, kernel_checked=False,
                    ann_all_proved=False, refinement='original operation per output coordinate')
    (destination / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    export_coordinates(args.data, args.destination)
