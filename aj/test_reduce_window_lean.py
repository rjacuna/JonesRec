"""Kernel rejection controls for the generated reduction certificates.

Run after: cd lean && lake build JonesRec.Ore.PolyAction JonesRec.Ore.SingularWindow
Then: python3 aj/test_reduce_window_lean.py
"""
from pathlib import Path
import subprocess
import tempfile
from reduce_window import multiply, lean_reduction

ROOT = Path(__file__).resolve().parents[1]
B = {(1, 0, 0): 1, (0, 0, 1): -1}
T = {(1, 0, 0): 1, (0, 0, 0): -2}
source = lean_reduction(multiply(T, B), T, B, {0: {0: 1}, 1: {1: 1}})
lines = source.splitlines()


def tamper(prefix, old, new):
    output = []
    changed = False
    for line in lines:
        if line.startswith(prefix):
            assert old in line
            line = line.replace(old, new, 1)
            changed = True
        output.append(line)
    assert changed
    return '\n'.join(output) + '\n'


cases = {
    'original': (source, True),
    'wrong_product': (tamper('noncomputable def P ', '(2 : RatFunc ℚ)', '(3 : RatFunc ℚ)'), False),
    'wrong_value': (tamper('noncomputable def values ', 'q ^ 1', 'q ^ 2'), False),
    'wrong_leading_witness': (source.replace('(by decide) (by norm_num)', '(by decide) (by decide)', 1)
        .replace('then (1 : ℚ) else (0)', 'then (0 : ℚ) else (0)', 1), False),
}
with tempfile.TemporaryDirectory(prefix='jonesrec-window-') as tmp:
    for name, (text, should_pass) in cases.items():
        path = Path(tmp) / (name + '.lean')
        path.write_text(text)
        result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT / 'lean',
                                capture_output=True, text=True, timeout=120)
        passed = result.returncode == 0 and 'sorryAx' not in result.stdout + result.stderr
        if passed != should_pass:
            raise AssertionError(name + '\n' + result.stdout + result.stderr)
        print(name + ': ' + ('kernel accepted' if passed else 'kernel rejected'), flush=True)
