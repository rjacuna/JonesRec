"""Audit complete radial strips without importing Sage or evaluating U/V.

Only small geometric receipts are written. Original matrices and checkpoints
are untouched. These regression receipts are not inputs to the Lean proof.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
import peripheral_collar as C
from le_geometry import knot,shrunk


def main():
    ap=argparse.ArgumentParser()
    ap.parse_args()
    files=['twobridge/peripheral_collar.py','twobridge/le_geometry.py',
           'twobridge/geometry_certificate.py']
    hashes=lambda:{f:hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in files}
    before=hashes()
    cases=[(3,1),(5,3),(13,5),(27,17)]
    records=[]
    start=time.monotonic()
    for p,m in cases:
        points,_=knot(p,m)
        print('auditing',(p,m),'vertices',len(points),flush=True)
        moved,cert=C.radial_collar(points,center=C.DEFAULT_CENTER)
        cert['meridional_patch']=C.isolated_closing_prism(points,moved)
        cert['presentation']=[p,m]
        cert['same_as_legacy_shrink']=moved==shrunk(points)
        records.append(cert)
    if hashes()!=before:
        raise RuntimeError('source changed during collar audit; no receipt published')
    result={'sources':before,'cases':records,'elapsed_seconds':time.monotonic()-start,
            'scope':'complete radial annulus and isolated meridional patch; not linking/framing or Lean certificate instantiation'}
    target=Path(__file__).with_name('radial-collar-small-2026-10-21.json')
    target.write_text(json.dumps(result,indent=2)+'\n')
    print('saved',target,flush=True)


if __name__=='__main__':
    main()
