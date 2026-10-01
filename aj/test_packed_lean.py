"""Kernel acceptance and rejection of packed inverse certificates."""
from pathlib import Path
import importlib.util
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('packed_pilot', ROOT / 'lean/gen/packed/pilot.py')
pilot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pilot)


def main():
    A = [[1, 2, 3], [0, 1, 4], [5, 6, 0]]
    B = pilot.inverse(A, 89)
    source = pilot.generate(A, B, 89)
    bad = [row[:] for row in B]
    bad[0][0] = (bad[0][0] + 1) % 89
    variants = {'original': source, 'wrong_inverse': pilot.generate(A, bad, 89),
                'wrong_pack': source.replace('def pa : Fin n → ℕ := fun i =>',
                                            'def pa : Fin n → ℕ := fun i => 1 +')}
    with tempfile.TemporaryDirectory() as tmp:
        for name, text in variants.items():
            path = Path(tmp) / (name + '.lean')
            path.write_text(text)
            proc = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT / 'lean',
                                  capture_output=True, text=True, timeout=120)
            accepted = proc.returncode == 0 and 'sorryAx' not in proc.stdout + proc.stderr
            if accepted != (name == 'original'):
                raise AssertionError(name + '\n' + proc.stdout + proc.stderr)
            print(name + ': kernel ' + ('accepted' if accepted else 'rejected'), flush=True)


if __name__ == '__main__':
    main()
