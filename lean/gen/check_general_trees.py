"""Bounded compilation and axiom audit of general TL fusion trees."""
import argparse,fcntl,hashlib,json
from pathlib import Path
from check_character import ordered_sources,compile_sources
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--resume',action='store_true');args=ap.parse_args()
    root=Path(__file__).resolve().parents[1]
    report=root/'.lake/general-trees-check.json'
    sources=ordered_sources(['JonesRec.TL.FusionTreeExamples']);prefix=[]
    with (root/'.lake/skeinuv-check.lock').open('w') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        if args.resume and report.exists():
            for p,r in zip(sources,json.loads(report.read_text())):
                if (r['source']!=str(p.relative_to(root)) or r['exit_code'] or
                    r['source_changed'] or r['unexpected_axioms'] or r['rejected_trust'] or
                    hashlib.sha256(p.read_bytes()).hexdigest()!=r['sha256']):break
                prefix.append(r)
        tail=root/'.lake/general-trees-tail.json'
        code=compile_sources(sources[len(prefix):],2048,180,tail,threads=1)
        report.write_text(json.dumps(prefix+json.loads(tail.read_text()),indent=2)+'\n')
        raise SystemExit(code)
