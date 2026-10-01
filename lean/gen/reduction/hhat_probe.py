"""Replay the existing modular Habiro factor discovery, preserving the factor.

sage -python lean/gen/reduction/hhat_probe.py 8_9 9
Only q=2 mod-p evidence; no generic annihilation or minimality claim.
Artifacts go to out/reduction_hhat, without changing stored operators.
"""
from pathlib import Path
import os, sys, runpy
ROOT=Path(__file__).resolve().parents[3]
C=ROOT/'out/casmin/C'
sys.path.insert(0,str(C))
sys.path.insert(0,str(ROOT/'aj'))
sys.path.insert(0,str(ROOT/'skein'))
knot,k=sys.argv[1],int(sys.argv[2])
(ROOT/'out/reduction_hhat').mkdir(parents=True, exist_ok=True)
os.environ['Q'] = '2'
os.chdir(ROOT/'out/reduction_hhat')
sys.argv=[str(C/'getH.py'),knot]
runpy.run_path(str(C/'getH.py'),run_name='__main__')
from sage.all import load,save
from hypsys import local_data
fn=f'loc_H_{knot}_all.sobj'
if not Path(fn).exists():
    R=load(f'H_{knot}_g2.sobj')
    save(local_data(R,2,[k],verbose=True),fn)
sys.argv=[str(C/'hhat_find.py'),'H',knot,str(k)]
source=(C/'hhat_find.py').read_text()
source += '''
    import json
    from pathlib import Path
    data=dict(knot=knot,q=g,p=int(p),order=k,kernel_dimension=int(K.dimension()),
        factor=[[int(a) for a in f.list()] for f in Gco],
        right_remainder_zero=bool(rem==0),windows=len(GC),nonzero_windows=len(nz),
        scope="modular evidence only; not a generic or global annihilation certificate")
    Path(f"probe_{knot}_g{g}.json").write_text(json.dumps(data,indent=2))
'''
exec(compile(source,str(C/'hhat_find.py'),'exec'))
