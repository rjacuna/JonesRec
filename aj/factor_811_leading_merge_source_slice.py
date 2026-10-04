"""Merge bounded producer slices for one actual source step, preserving pins.

This prepares untrusted metadata for exporters; no proof or receipt is reused
by this operation. Duplicate source rows must agree exactly.
"""
import argparse
import hashlib
import json
from pathlib import Path


def merge(inputs,bank,orbit,step,output):
    if output.exists():raise FileExistsError('preserve merged source slice')
    records={};pins=None
    for p in inputs:
        d=json.loads(p.read_text())
        if d['format']!='small-orbit-leading-source-integral-identities/1' or d['bank']!=bank:
            raise ValueError('wrong producer source bank')
        if pins is None:pins=d['input_pins']
        elif pins!=d['input_pins']:raise ValueError('different actual source/system snapshots')
        for r in d['records']:
            if r['orbit_index']!=orbit or r['step']!=step:continue
            col=r['source_column']
            if col in records and records[col]!=r:raise ValueError('conflicting source records')
            records[col]=r
    if set(records)!=set(range(14)):raise ValueError('actual A bank needs all14source columns')
    if bank!='A' or orbit!=0:raise ValueError('current bounded merger covers actual A0 bank')
    result=dict(format='small-orbit-leading-source-integral-identities/1',bank=bank,kernel_checked=False,
        whole_divisibility=False,whole_minimality=False,input_pins=pins,
        producer_inputs=[dict(path=str(p.resolve()),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in inputs],
        records=[records[i] for i in range(14)],parent_record_indices=[step*14+i for i in range(14)])
    output.write_text(json.dumps(result,indent=2)+'\n')
    return dict(records=14,kernel_checked=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,action='append',required=True)
    p.add_argument('--bank',choices=['A'],default='A');p.add_argument('--orbit',type=int,default=0)
    p.add_argument('--step',type=int,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    print(json.dumps(merge(a.input,a.bank,a.orbit,a.step,a.output)),flush=True)
