"""Build normalized guard certificates in serialized, watchdog-limited batches."""
import argparse,hashlib,json,subprocess,sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PREFIX='JonesRec.Holonomic.TargetClosureSourceDenominators811'


def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--first',type=int,default=0)
    ap.add_argument('--count',type=int,default=4)
    args=ap.parse_args()
    inventory=OUT/'actual_raw9_source_denominator_lean_export.json'
    data=json.loads(inventory.read_text());chunks=data['chunks']
    if args.first<0 or args.count<1 or args.first+args.count>len(chunks):
        raise ValueError('invalid bounded batch selection')
    atoms=ROOT/'lean/JonesRec/Holonomic/TargetClosureSourceDenominators811/Atoms.lean'
    results=[]
    for name in chunks[args.first:args.first+args.count]:
        module=atoms.parent/(name+'.lean')
        binding=dict(module_sha256=digest(module),atoms_sha256=digest(atoms),inventory_sha256=data['inventory_sha256'])
        fingerprint=hashlib.sha256(json.dumps(binding,sort_keys=True).encode()).hexdigest()[:16]
        stem=OUT/('actual_raw9_normalized_denominator_'+name+'_'+fingerprint)
        record=stem.with_suffix('.json');log=stem.with_suffix('.log')
        if record.exists():
            previous=json.loads(record.read_text())
            if previous.get('binding')!=binding or previous.get('exit_code')!=0:
                raise ValueError('preserve failed or mismatched batch record')
            results.append(previous);continue
        if log.exists():raise ValueError('preserve interrupted batch log: '+str(log))
        with log.open('w') as stream:
            code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT/'lean'),
                '--','lake','build',PREFIX+'.'+name],stdout=stream,stderr=subprocess.STDOUT)
        entry=dict(batch=name,binding=binding,exit_code=code,log=str(log.relative_to(ROOT)),
            source_semantics_proved=False,symbolic_closure_proved=False)
        record.write_text(json.dumps(entry,indent=2)+'\n')
        print(json.dumps(entry),flush=True)
        results.append(entry)
        if code:raise SystemExit(code)
    print(json.dumps(dict(completed_batches=len(results),first=args.first,
        source_semantics_proved=False,symbolic_closure_proved=False)),flush=True)


if __name__=='__main__':main()
