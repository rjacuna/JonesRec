"""Reproduce the full peripheral certificates and reject a wrong longitude power."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from peripheral_quotients import ROOT, emit


def check():
    records = []
    for p, q, label in [(9, 1, 'K91'), (27, 5, 'K96'), (45, 19, 'K923')]:
        target = ROOT/'lean/JonesRec/Character/Peripheral'/f'{label}.lean'
        expected, steps = emit(p, q, label)
        assert target.read_text() == expected, f'{label}: stale certificate'
        # Keep just the first proof, so a later error cannot disguise acceptance.
        prefix = expected.split('theorem checked0 :')[0]
        first = 'theorem checked0 :' + expected.split('theorem checked0 :')[1].splitlines()[0]
        damaged = first.replace(f'peripheralComparison {p} {q} 3',
                                f'peripheralComparison {p} {q} 1')
        assert damaged != first
        tail = f'\nend Peripheral\nend JonesRec.Character.Presentations.{label}\n'
        with tempfile.TemporaryDirectory(prefix='peripheral-negative-') as tmp:
            file = Path(tmp)/'Negative.lean'
            file.write_text(prefix+damaged+tail)
            result = subprocess.run(['lake','env','lean','-j1','-M8192',str(file)],
                                    cwd=ROOT/'lean',capture_output=True,text=True,timeout=120)
            assert result.returncode != 0, f'{label}: accepted wrong longitude power'
            assert 'decide' in result.stdout and 'error' in result.stdout, result.stdout+result.stderr
        records.append(dict(knot=label,rewrites=steps,regenerated_exactly=True,
                            wrong_longitude_power_rejected=True,
                            sha256=hashlib.sha256(target.read_bytes()).hexdigest()))
        print(f'PASS {label}: exact regeneration and kernel rejects degree 1',flush=True)
    return records


if __name__ == '__main__':
    records=check()
    output=ROOT/'lean/validation/peripheral-negative-2026-10-08.json'
    output.write_text(json.dumps(records,indent=2)+'\n')
