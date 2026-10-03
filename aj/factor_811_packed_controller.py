"""Resume bounded, guarded batches of the actual 87 specialized witness leaves.

Each class is exported and Lean-checked in separate watchdog jobs. Completed
outputs are retained; an existing failed/incomplete log is never retried
implicitly. This closes witness leaves, not edge/orbit coverage or minimality.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import re
import sys

ROOT=Path(__file__).resolve().parents[1]
GUARD=ROOT/'aj/memory_guard.py'


def run_guard(cwd, command, log):
    with log.open('x') as stream:
        result=subprocess.run([sys.executable,str(GUARD),'--cwd',str(cwd),'--']+command,
                              stdout=stream,stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError('guarded job failed (%s): %s; preserve outputs and inspect before retry'
                           % (result.returncode,log))


def check_axiom_audit(text, order, ci):
    names = ['JonesRec.Ore.Sys.K811Q2Order%s.class_excluded_%s' % (order,ci),
             'JonesRec.Ore.Sys.K811Q2Order%sClass%s.class_excluded_%s' % (order,ci,ci)]
    name = names[1]
    matches = []
    for candidate in names:
        matches.extend(re.findall(re.escape("'"+candidate+"' depends on axioms:")+r"\s*\[([^\]]*)\]", text))
    if len(matches) != 1:
        raise RuntimeError('missing or duplicate exact exclusion axiom audit: '+name)
    axioms = {x.strip() for x in matches[0].split(',') if x.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}:
        raise RuntimeError('nonstandard exclusion axiom audit: '+repr(sorted(axioms)))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--certificate',type=Path,default=ROOT/'out/mincert/8_11_g2_system.json')
    ap.add_argument('--output-dir',type=Path,default=ROOT/'out/mincert/8_11_packed_leaves')
    ap.add_argument('--max-classes',type=int,default=1)
    args=ap.parse_args()
    args.certificate = args.certificate.resolve()
    args.output_dir = args.output_dir.resolve()
    if not 1 <= args.max_classes <= 87:
        raise ValueError('bounded batch size 1..87 required')
    args.output_dir.mkdir(parents=True,exist_ok=True)
    cert=json.loads(args.certificate.read_text())
    done=0
    for order in [2,1,12,3,11]:
        for ci in range(len(cert['orders'][str(order)]['classes'])):
            stem=args.output_dir/('order%s_class%s'%(order,ci))
            receipt=stem.with_suffix('.checked.json')
            if receipt.exists():
                evidence=json.loads(receipt.read_text())
                if (evidence.get('format') != 'actual-orbit-leaf/1'
                        or evidence.get('kernel_checked') is not True
                        or evidence.get('target_order') != order
                        or evidence.get('class_index') != ci
                        or evidence.get('source_order') != cert['orders'][str(order)]['k']):
                    raise RuntimeError('invalid checked receipt scope: '+str(receipt))
                check_axiom_audit(stem.with_suffix('.lean.log').read_text(),order,ci)
                if evidence['certificate_sha256'] != hashlib.sha256(args.certificate.read_bytes()).hexdigest():
                    raise RuntimeError('receipt bound to a different source certificate')
                for kind in ['lean','matrix']:
                    path=Path(evidence[kind+'_path'])
                    if hashlib.sha256(path.read_bytes()).hexdigest()!=evidence[kind+'_sha256']:
                        raise RuntimeError('completed artifact changed: '+str(path))
                continue
            logs=[stem.with_suffix('.export.log'),stem.with_suffix('.lean.log')]
            lean=stem.with_suffix('.lean'); matrix=stem.with_suffix('.matrix.json')
            if any(p.exists() for p in logs+[lean,matrix]):
                raise RuntimeError('incomplete class must be inspected explicitly: '+str(stem))
            run_guard(ROOT,['/usr/local/bin/sage','-python',str(ROOT/'aj/factor_811_packed_export.py'),
                '--certificate',str(args.certificate),'--order',str(order),'--class-index',str(ci),
                '--output',str(lean),'--matrix-output',str(matrix)],logs[0])
            run_guard(ROOT/'lean',['lake','env','lean',str(lean)],logs[1])
            audit=logs[1].read_text()
            check_axiom_audit(audit,order,ci)
            data=dict(format='actual-orbit-leaf/1',target_order=order,class_index=ci,
                source_order=cert['orders'][str(order)]['k'],kernel_checked=True,
                minimality='not_certified',certificate_sha256=hashlib.sha256(args.certificate.read_bytes()).hexdigest())
            for kind,path in [('lean',lean),('matrix',matrix)]:
                data[kind+'_path']=str(path.resolve())
                data[kind+'_sha256']=hashlib.sha256(path.read_bytes()).hexdigest()
            receipt.write_text(json.dumps(data,indent=2)+'\n')
            print(json.dumps(dict(target_order=order,class_index=ci,kernel_checked=True)),flush=True)
            done+=1
            if done>=args.max_classes:
                return


if __name__=='__main__':
    main()
