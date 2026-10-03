"""Kernel-check bounded sparse Frobenius modules with immutable receipts.

Every compiler invocation uses the repository memory guard. Receipts bind
source, compiled module, exact theorem audit and the complete split manifest;
only the final actual-can theorem is an irreducibility endpoint.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
STANDARD={'propext','Classical.choice','Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(text,name):
    matches=re.findall(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
    if len(matches)!=1:
        raise ValueError('missing or duplicate exact theorem audit: '+name)
    axioms={a.strip() for a in matches[0].split(',') if a.strip()}
    if not axioms<=STANDARD or 'sorryAx' in text or 'error:' in text:
        raise ValueError('nonstandard axiom or compiler failure: '+repr(axioms))
    return sorted(axioms)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--manifest',type=Path,required=True)
    p.add_argument('--output-dir',type=Path,required=True)
    p.add_argument('--max-modules',type=int)
    a=p.parse_args(); manifest=json.loads(a.manifest.read_text())
    if manifest['format']!='split-sparse-frobenius/1' or manifest['kernel_checked'] is not False:
        raise ValueError('expected an untrusted complete split manifest')
    a.output_dir.mkdir(parents=True,exist_ok=True)
    checked=0; ns='JonesRec.Ore.Check.K811.KernelOrbitSparse'+manifest['bank']
    for m in manifest['modules']:
        source=Path(m['path']); name=m['module'].split('.')[-1]
        expected=manifest['actual_theorem'] if name=='Actual' else ns+'.power'+('0' if name=='Data' else str(int(name.split('_')[-1])))
        olean=ROOT/'lean/.lake/build/lib/lean'/Path(*m['module'].split('.')).with_suffix('.olean')
        receipt=a.output_dir/(name+'.checked.json'); log=a.output_dir/(name+'.lean.log')
        if sha(source)!=m['sha256']:
            raise ValueError('source differs from immutable manifest: '+str(source))
        if receipt.exists():
            r=json.loads(receipt.read_text())
            if r.get('format')!='sparse-frobenius-chunk/1' or r.get('kernel_checked') is not True or r.get('module')!=m['module'] or r.get('source_sha256')!=sha(source) or r.get('olean_sha256')!=sha(olean) or r.get('manifest_sha256')!=sha(a.manifest) or r.get('audited_theorem')!=expected:
                raise ValueError('invalid chunk receipt: '+str(receipt))
            audit(log.read_text(),expected)
            continue
        if log.exists():
            raise FileExistsError('preserve and diagnose existing incomplete check: '+str(log))
        olean.parent.mkdir(parents=True,exist_ok=True)
        cmd=[sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT/'lean'),'--','lake','env','lean','-s','65536','-o',str(olean),str(source)]
        with log.open('w') as output:
            result=subprocess.run(cmd,stdout=output,stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError('guarded chunk failed with exit%d: %s'%(result.returncode,log))
        axioms=audit(log.read_text(),expected)
        receipt.write_text(json.dumps(dict(format='sparse-frobenius-chunk/1',module=m['module'],
          kernel_checked=True,source_sha256=sha(source),olean_sha256=sha(olean),
          audited_theorem=expected,axioms=axioms,manifest_sha256=sha(a.manifest),
          actual_irreducibility=(name=='Actual')),indent=2)+'\n')
        print(json.dumps(dict(module=m['module'],kernel_checked=True)),flush=True)
        checked+=1
        if a.max_modules is not None and checked>=a.max_modules:
            break
