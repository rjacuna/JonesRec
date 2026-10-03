"""Guarded kernel replay of bounded actual packed class modules."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from factor_811_sparse_split_check import ROOT,sha,audit


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--manifest',type=Path,required=True)
    p.add_argument('--output-dir',type=Path,required=True)
    p.add_argument('--max-modules',type=int)
    a=p.parse_args();manifest=json.loads(a.manifest.read_text())
    if manifest['format']!='split-packed-class/1' or manifest['kernel_checked'] is not False:
        raise ValueError('expected an untrusted complete class manifest')
    a.output_dir.mkdir(parents=True,exist_ok=True)
    checked=0
    for m in manifest['modules']:
        source=Path(m['path']);name=m['module'].split('.')[-1]
        olean=ROOT/'lean/.lake/build/lib/lean'/Path(*m['module'].split('.')).with_suffix('.olean')
        receipt=a.output_dir/(name+'.checked.json');log=a.output_dir/(name+'.lean.log')
        if sha(source)!=m['sha256']:
            raise ValueError('source differs from immutable manifest: '+str(source))
        scope=dict(format='split-packed-class-chunk/1',kernel_checked=True,
          target_order=manifest['target_order'],class_index=manifest['class_index'],
          module=m['module'],source_sha256=sha(source),manifest_sha256=sha(a.manifest),
          audited_theorems=m['audited_theorems'])
        if receipt.exists():
            r=json.loads(receipt.read_text())
            if any(r.get(k)!=v for k,v in scope.items()) or r.get('olean_sha256')!=sha(olean):
                raise ValueError('invalid checked receipt: '+str(receipt))
            for theorem in m['audited_theorems']:audit(log.read_text(),theorem)
            continue
        if log.exists():raise FileExistsError('preserve existing incomplete check: '+str(log))
        olean.parent.mkdir(parents=True,exist_ok=True)
        command=[sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT/'lean'),'--',
          'lake','env','lean','-s','65536','-o',str(olean),str(source)]
        with log.open('x') as output:
            result=subprocess.run(command,stdout=output,stderr=subprocess.STDOUT)
        if result.returncode:raise RuntimeError('guarded module failed (%d): %s'%(result.returncode,log))
        audits={theorem:audit(log.read_text(),theorem) for theorem in m['audited_theorems']}
        receipt.write_text(json.dumps(dict(**scope,olean_sha256=sha(olean),axioms=audits,
          actual_class_exclusion=(name=='Actual'),minimality='not_certified'),indent=2)+'\n')
        print(json.dumps(dict(module=m['module'],kernel_checked=True)),flush=True)
        checked+=1
        if a.max_modules is not None and checked>=a.max_modules:break
