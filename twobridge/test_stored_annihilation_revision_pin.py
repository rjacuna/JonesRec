"""Preferred H/A changes during CRT must not retarget the exact certificate."""
import json
import sqlite3
import tempfile
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

import automate_stored_annihilation as auto
import annihilation_orbit_crt as crt
import certify_stored_annihilation as core
import verify_stored_annihilation as verifier
from annihilation_inputs import stored_operator
from skein_store import digest
from trefoil_pipeline import ROOT


def check():
    fixture = json.loads(next((ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json')).read_text())
    trace = fixture['design']['trace']
    H, A = fixture['design']['stored_H'], fixture['design']['stored_A']
    from contextlib import ExitStack
    with tempfile.TemporaryDirectory() as directory, ExitStack() as patches:
        directory = Path(directory)
        ops = directory/'operators.sqlite'
        with closing(sqlite3.connect(ops)) as db, db:
            db.execute('CREATE TABLE ops (id INTEGER PRIMARY KEY, knot TEXT, kind TEXT, '
                       'ord INTEGER, terms INTEGER, valid INTEGER, coeffs TEXT)')
            for kind, record in [('C', H), ('A', A)]:
                db.execute('INSERT INTO ops VALUES (?,?,?,?,?,?,?)',
                           (record['revision'], '3_1', kind, record['order'],
                            len(record['coefficients']), 1, json.dumps(record['coefficients'])))
        def export(name, data):
            path = directory/(name+'_'+digest(data)+'.json')
            path.write_text(json.dumps(data))
            return str(path)
        def get_operator(knot, kind, *, revision=None):
            return stored_operator(knot, kind, path=ops, revision=revision)
        for module in (auto, crt, core):
            patches.enter_context(patch.object(module, 'DEFAULT_DB', directory/'facts.sqlite'))
            patches.enter_context(patch.object(module, 'immutable_export', export))
        for module in (auto, core):
            patches.enter_context(patch.object(module, 'load', lambda *args: trace))
        for module in (auto, core, verifier):
            patches.enter_context(patch.object(module, 'stored_operator', get_operator))
        changed = []
        real_certify = core.run
        def certify_after_preference_change(*args, **kwargs):
            # Publish new preferred revisions after discovery, before checking.
            # The new A is deliberately false; accidentally using it must fail.
            with closing(sqlite3.connect(ops)) as db, db:
                for kind, record in [('C', H), ('A', A)]:
                    rows = record['coefficients'] if kind == 'C' else [[0, 0, 0, 1]]
                    db.execute('INSERT INTO ops VALUES (?,?,?,?,?,?,?)',
                               (record['revision']+10000, '3_1', kind,
                                record['order'] if kind == 'C' else 0,
                                len(rows), 2, json.dumps(rows)))
            changed.append(True)
            return real_certify(*args, **kwargs)
        patches.enter_context(patch.object(auto, 'certify', certify_after_preference_change))
        certificate = auto.run('3_1')
        assert changed and certificate['stored_A_in_Ann_J']
        assert certificate['design']['stored_H'] == H
        assert certificate['design']['stored_A'] == A
        assert get_operator('3_1', 'C')['revision'] != H['revision']
        assert get_operator('3_1', 'A')['revision'] != A['revision']
        assert verifier.verify_payload(certificate, rebuild_geometry=False)['stored_A_in_Ann_J']
    print('PASS exact trefoil certificate and independent replay keep both discovery revisions after preferred H/A changes', flush=True)


if __name__ == '__main__':
    check()
