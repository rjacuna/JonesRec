"""Emit scalar weights for the actual shared-frame class0 witness.

The saved producer leaf supplies proposals only. Every emitted transition and
weight is checked against the actual source definitions in Lean. No exclusion
or minimality is inferred by this exporter. Existing sources are immutable.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path


def export(leaf, root, manifest):
    source = leaf.read_text()
    prefix = 'JonesRec.Ore.Check.K811.SharedWeightedClass0'
    ns = 'JonesRec.Ore.Sys.K811Q2Order3Class0'
    directory = root / 'lean' / Path(*prefix.split('.')) / 'Weights'
    scalars = {int(j): int(v) for j, v in re.findall(
        r'^def ss(\d+) :[^\n]+ := (\d+)$', source, re.M)}
    weights = {int(j): int(v) for j, v in re.findall(
        r'^theorem coefficient(\d+) :[^\n]+ = \((\d+) : ZMod ww.p\)',
        source, re.M)}
    if set(weights) != set(range(46)) or set(scalars) != set(range(47)):
        raise ValueError('expected the complete 46-step class0 scalar proposal')
    paths = [directory / f'Weight{j:02d}.lean' for j in range(46)]
    if manifest.exists() or any(p.exists() for p in paths):
        raise FileExistsError('preserve existing source/manifest')
    directory.mkdir(parents=True, exist_ok=True)
    modules = []
    opts = ('set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
            'set_option Elab.async false\n')
    for j, path in enumerate(paths):
        imports = f'import {prefix}.Frames.Frame{j:02d}\n'
        if j:
            imports += f'import {prefix}.Weights.Weight{j-1:02d}\n'
        text = imports + opts + f'namespace {ns}\n'
        text += 'open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv\n'
        if j == 0:
            text += f'def ss0 : ZMod ww.p := {scalars[0]}\n'
        text += (f'def ss{j+1} : ZMod ww.p := {scalars[j+1]}\n'
                 f'def weightNat{j} : ℕ := {weights[j]}\n'
                 f'theorem coefficient{j} : ee.getD {j} 0 * ss{j} * '
                 f'(DD xx{j} * Di) = (weightNat{j} : ZMod ww.p) := by decide +kernel\n'
                 f'theorem spos{j} : ss{j} * (denv xx{j} * iv (numv xx{j})) '
                 f'= ss{j+1} := by decide +kernel\nend {ns}\n')
        audits = [f'{ns}.coefficient{j}', f'{ns}.spos{j}']
        text += ''.join('#print axioms ' + a + '\n' for a in audits)
        path.write_text(text)
        modules.append(dict(module=prefix + f'.Weights.Weight{j:02d}',
                            path=str(path.resolve()),
                            source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                            audited_theorems=audits, semantic_division=False))
    manifest.write_text(json.dumps(dict(
        format='actual-two-step-binding-pilot/1', kernel_checked=False,
        scope='actual scalar weights only; not a class exclusion',
        modules=modules), indent=2) + '\n')
    return len(modules)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--leaf', type=Path, required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    args = parser.parse_args()
    print(export(args.leaf, Path(__file__).resolve().parents[1], args.manifest))
