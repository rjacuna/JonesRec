"""Kernel rejection controls for constructive sequence certificates (plain Python).
Run after sage -python lean/gen/reduction/ann_pilots.py.
"""
from pathlib import Path
import subprocess,tempfile
ROOT=Path(__file__).resolve().parents[1]
source=(ROOT/'lean/JonesRec/Ore/Check/Ann/Constructed.lean').read_text()

def change_line(prefix,old,new):
    lines=source.splitlines(); found=False
    for i,line in enumerate(lines):
        if line.startswith(prefix):
            assert old in line
            lines[i]=line.replace(old,new,1); found=True
    assert found
    return '\n'.join(lines)+'\n'

variants={
    'original':source,
    'wrong_transition':change_line('noncomputable def M ', 'q ^ 1', 'q ^ 2'),
    'wrong_initial_state':change_line('noncomputable def v0 ', ', 0]', ', 1]'),
    'wrong_multiplier':change_line('noncomputable def U ', '(-1 : RatFunc ℚ)', '(-2 : RatFunc ℚ)'),
}
with tempfile.TemporaryDirectory() as tmp:
    for name,text in variants.items():
        path=Path(tmp)/(name+'.lean'); path.write_text(text)
        proc=subprocess.run(['lake','env','lean',str(path)],cwd=ROOT/'lean',capture_output=True,text=True,timeout=120)
        passed=proc.returncode==0 and 'sorryAx' not in proc.stdout+proc.stderr
        if passed!=(name=='original'):
            raise AssertionError(name+'\n'+proc.stdout+proc.stderr)
        print(name+': kernel '+('accepted' if passed else 'rejected'),flush=True)
