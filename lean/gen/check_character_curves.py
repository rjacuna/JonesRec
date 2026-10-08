"""Reproduce full trace equations and ensure a false word transition is rejected.

Run with Sage's Python. Sage supplies polynomial arithmetic; the positive
certificates and the deliberately corrupted transitions are checked by Lean.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from character_curves import ROOT, emit


def check():
    records, data = [], {}
    for p, q, label in [(27, 5, 'K96'), (45, 19, 'K923'), (27, 17, 'K811')]:
        target = ROOT/'lean/JonesRec/Character/Curves'/f'{label}.lean'
        source, row = emit(p, q, label)
        assert target.read_text() == source, f'{label}: stale certificate'
        data[label] = row
        prefix = source.split('def state2 ')[0]
        damaged = prefix.replace('= state1 x z := by', '= state0 x z := by', 1)
        assert damaged != prefix
        damaged += f'\nend JonesRec.Character.Curves.{label}\n'
        with tempfile.TemporaryDirectory(prefix='trace-curve-negative-') as tmp:
            file = Path(tmp)/'Negative.lean'
            file.write_text(damaged)
            result = subprocess.run(
                ['lake', 'env', 'lean', '-j1', '-M8192', str(file)],
                cwd=ROOT/'lean', capture_output=True, text=True, timeout=90)
            assert result.returncode != 0, f'{label}: accepted false transition'
            assert 'unsolved goals' in result.stdout, result.stdout+result.stderr
        records.append(dict(knot=label, regenerated_exactly=True,
                            false_transition_rejected=True,
                            sha256=hashlib.sha256(target.read_bytes()).hexdigest()))
        print(f'PASS {label}: exact regeneration and false transition rejected', flush=True)
    actual = json.loads((ROOT/'aj/data/character_curves.json').read_text())
    assert actual == data, 'stale trace-curve data'
    return records


if __name__ == '__main__':
    records = check()
    (ROOT/'lean/validation/trace-curves-negative-2026-10-08.json').write_text(
        json.dumps(records, indent=2)+'\n')
