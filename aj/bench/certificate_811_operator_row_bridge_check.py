"""Check bounded operator bridges, including axiom-free integer-list proofs.

The shared checker expects a nonempty axiom report. Exact list equalities can
have no axioms at all; handle that Lean report explicitly without weakening
the standard-axiom check. Every compilation still uses the memory guard.
"""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'aj'))
import factor_811_two_step_binding_check as checker
from factor_811_sparse_split_check import audit as standard_audit, sha


def audit(text, name):
    empty = re.findall(r"'"+re.escape(name)+r"' does not depend on any axioms", text)
    nonempty = re.findall(r"'"+re.escape(name)+r"' depends on axioms:", text)
    if len(empty)+len(nonempty) != 1 or 'sorryAx' in text or 'error:' in text:
        raise ValueError('missing, duplicate or failed theorem audit: '+name)
    return [] if empty else standard_audit(text, name)


def adopt_success(manifest_path, output_dir):
    """Recover a successful compilation rejected only by the old audit parser."""
    manifest = json.loads(manifest_path.read_text())
    events = [json.loads(line) for line in (ROOT/'out/memory_guard.jsonl').read_text().splitlines()]
    for entry in manifest['modules']:
        source = Path(entry['path'])
        label = entry['module'].split('.')[-1]
        receipt = output_dir/(label+'.checked.json')
        log = output_dir/(label+'.lean.log')
        if receipt.exists() or not log.exists():
            continue
        text = log.read_text()
        token = re.search(r'memory_guard\.jsonl\.([0-9a-f-]+)\.status\.json', text).group(1)
        if not any(e.get('token') == token and e.get('event') == 'runner_finished'
                   and e.get('exit_code') == 0 for e in events):
            raise ValueError('existing compilation has no successful guard exit')
        if sha(source) != entry['source_sha256']:
            raise ValueError('source changed after prepared manifest')
        axioms = {name: audit(text, name) for name in entry['audited_theorems']}
        olean = ROOT/'lean/.lake/build/lib/lean'/Path(*entry['module'].split('.')).with_suffix('.olean')
        record = dict(format='actual-two-step-binding/1', kernel_checked=True,
            module=entry['module'], source_sha256=sha(source), manifest_sha256=sha(manifest_path),
            audited_theorems=entry['audited_theorems'], semantic_division=entry['semantic_division'],
            sysfacts='not_certified', minimality='not_certified', olean_sha256=sha(olean), axioms=axioms)
        receipt.write_text(json.dumps(record, indent=2)+'\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--adopt-existing-success', action='store_true')
    parser.add_argument('--max-modules', type=int)
    args = parser.parse_args()
    checker.audit = audit
    if args.adopt_existing_success:
        adopt_success(args.manifest, args.output_dir)
    checker.check(args.manifest, args.output_dir, args.max_modules)


if __name__ == '__main__':
    main()
