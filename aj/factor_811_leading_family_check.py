"""Resume actual leading-source records with distinct immutable receipt scopes.

Each record checks through the shared watchdog via the bounded binding checker.
Family metadata never counts as a proof; every emitted source endpoint must
have a matching kernel receipt. Completed records survive a later failure.
"""
import argparse
import hashlib
import json
from pathlib import Path
from factor_811_binding_batch_check import check, reuse


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(family, output, batch_size):
    data = json.loads(family.read_text())
    if data['format'] != 'actual-leading-source-semantic-family/1' or data['kernel_checked'] is not False:
        raise ValueError('expected an untrusted leading-source family')
    seen = set()
    for record in data['record_manifests']:
        index = record['original_record_index']
        if index in seen:
            raise ValueError('duplicate record index')
        seen.add(index)
        manifest = Path(record['path'])
        if sha(manifest) != record['sha256']:
            raise ValueError('changed record manifest')
        scope = json.loads(manifest.read_text())
        if scope['original_record_index'] != index:
            raise ValueError('record index mismatch')
        directory = output / ('record'+str(index))
        check(manifest, directory, batch_size)
        if not all(reuse(e, manifest, directory) for e in scope['modules']):
            raise RuntimeError('incomplete record')
        print(json.dumps(dict(original_record_index=index, kernel_checked=True,
            whole_divisibility=False, whole_minimality=False)), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--family', type=Path, required=True)
    p.add_argument('--output-dir', type=Path, required=True)
    p.add_argument('--batch-size', type=int, default=2)
    args = p.parse_args()
    run(args.family, args.output_dir, args.batch_size)
