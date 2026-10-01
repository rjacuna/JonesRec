"""Run with Sage: kernel acceptance and rejection for generated telescopers."""
import subprocess,tempfile
from pathlib import Path
from telescoping import search,q,lean_identity

ROOT=Path(__file__).resolve().parents[1]
result=search(q,2,0,0)
assert result is not None
with tempfile.TemporaryDirectory() as tmp:
    for corrupt in (False,True):
        trial=dict(result)
        trial['coefficients']=list(result['coefficients'])
        if corrupt:
            trial['coefficients'][0]+=1
        path=Path(tmp)/('Bad.lean' if corrupt else 'Good.lean')
        path.write_text(lean_identity(trial))
        proc=subprocess.run(['lake','env','lean',str(path)],cwd=ROOT/'lean',capture_output=True,text=True)
        accepted=proc.returncode==0 and 'sorryAx' not in proc.stdout+proc.stderr
        assert accepted != corrupt,proc.stdout+proc.stderr
print('Kernel accepts the telescope and rejects a changed coefficient.')
