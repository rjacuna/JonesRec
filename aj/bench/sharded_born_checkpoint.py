"""Bounded-memo storage for an exact pullback's vector state.

Each coordinate is a separate Sage pickle, verified before publication.
This avoids retaining pickle reductions for an entire large rational row.
The manifest hashes every shard; interrupted directories are preserved.
This is producer storage, not an annihilation certificate.
"""
import hashlib
import json
from pathlib import Path
from sage.all import vector
from streaming_sage_pickle import save, load
from literal_serialization_equal import literal_equal


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def save_state(path, state, report):
    path = Path(path)
    temporary = path.with_name(path.name + '_writing')
    if path.exists() or temporary.exists():
        raise ValueError('preserve completed or interrupted sharded checkpoint')
    temporary.mkdir()
    manifest = dict(format='born-vectors-v1', report=report, vectors={})
    for index, (name, row) in enumerate(state.items()):
        parent_file = f'{index:02d}_parent.sobj'
        save(row.base_ring(), str(temporary / parent_file))
        entry = dict(length=len(row), parent=parent_file,
                     parent_sha256=digest(temporary / parent_file), coordinates=[])
        for j, value in enumerate(row):
            filename = f'{index:02d}_{j:04d}.sobj'
            shard = temporary / filename
            save(value, str(shard))
            restored = load(str(shard))
            if not literal_equal(value, restored):
                raise ArithmeticError(f'checkpoint coordinate changed: {name}[{j}]')
            del restored
            entry['coordinates'].append(dict(file=filename, sha256=digest(shard)))
        manifest['vectors'][name] = entry
    (temporary / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    temporary.rename(path)
    return manifest


def load_state(path, *, names=None):
    """Load and hash-check only requested vectors, or the complete state."""
    path = Path(path)
    manifest = json.loads((path / 'manifest.json').read_text())
    if manifest['format'] != 'born-vectors-v1':
        raise ValueError('unsupported sharded checkpoint')

    def checked(filename, expected):
        # Shards must stay inside the checkpoint, including malformed manifests.
        if Path(filename).name != filename:
            raise ValueError('invalid checkpoint shard path')
        shard = path / filename
        if digest(shard) != expected:
            raise ArithmeticError('checkpoint shard hash changed: ' + filename)
        return load(str(shard))

    selected = manifest['vectors'] if names is None else tuple(names)
    if any(name not in manifest['vectors'] for name in selected):
        raise ValueError('requested vector is absent from checkpoint')
    state = {}
    for name in selected:
        entry = manifest['vectors'][name]
        if len(entry['coordinates']) != entry['length']:
            raise ArithmeticError('checkpoint vector length differs')
        ring = checked(entry['parent'], entry['parent_sha256'])
        state[name] = vector(ring, [checked(c['file'], c['sha256'])
                                   for c in entry['coordinates']])
    return dict(state=state, report=manifest['report'])


def save_output(path, payload):
    """Store a physical row and every original vector recipe exactly."""
    state = {'row': payload['row']}
    metadata = {}
    for name, value in payload['recipe'].items():
        if name.startswith('original_'):
            state[name] = value
        else:
            metadata[name] = value
    # Check metadata is JSON data before writing any shards.
    json.dumps(metadata)
    return save_state(path, state, dict(output_report=payload['report'],
                                       recipe_metadata=metadata))


def load_output(path, *, row_only=False):
    """Read only the physical row when the consumer does not use flux recipes.

    Only consumed shards are loaded and checked. The caller must still bind
    the manifest and its original input hashes.
    """
    payload = load_state(path, names=('row',) if row_only else None)
    state = payload['state']
    row = state.pop('row')
    if row_only:
        return dict(row=row, report=payload['report']['output_report'])
    recipe = dict(payload['report']['recipe_metadata'])
    recipe.update(state)
    return dict(row=row, recipe=recipe, report=payload['report']['output_report'])


def self_test():
    from tempfile import TemporaryDirectory
    from sage.all import QQ, PolynomialRing
    ring = PolynomialRing(QQ, ['v', 'N']).fraction_field()
    v, n = ring.gens()
    y_ring = PolynomialRing(ring, 'Y').fraction_field()
    y = y_ring.gen()
    state = dict(incoming=vector(ring, [(v+n)/(v*n+1), 0]),
                 flux=vector(y_ring, [(y-v)/(y+n), 1]))
    with TemporaryDirectory() as folder:
        path = Path(folder)/'stage'
        manifest = save_state(path, state, {'ann_all_proved': False})
        assert literal_equal(load_state(path)['state'], state)
        try:
            save_state(path, state, {})
        except ValueError:
            pass
        else:
            raise AssertionError('completed checkpoint overwritten')
        shard = path/manifest['vectors']['incoming']['coordinates'][0]['file']
        with shard.open('ab') as stream:
            stream.write(b'mutation')
        try:
            load_state(path)
        except ArithmeticError:
            pass
        else:
            raise AssertionError('modified checkpoint accepted')
    print(json.dumps(dict(exact_nested_vector_roundtrip=True,
                          overwrite_rejected=True, mutation_rejected=True)))


if __name__ == '__main__':
    self_test()
