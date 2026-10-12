"""Fresh complete automatic CRT -> actual Jones -> independent replay.

No final-certifier stub. Geometry remains an explicitly identified input.
All newly generated bindings and exports live in a temporary database.
"""
import copy
import json
import tempfile
from pathlib import Path
import automate_stored_annihilation as auto
import annihilation_orbit_crt as crt
import certify_stored_annihilation as core
import verify_stored_annihilation as verifier
from annihilation_trace import ForwardTrace
from annihilation_checks import orbit_rows
from skein_store import Store,digest
from trefoil_pipeline import ROOT


def check():
    fixture=json.loads(next((ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json')).read_text())
    trace=fixture['design']['trace'];H=fixture['design']['stored_H'];A=fixture['design']['stored_A']
    patched=[]
    def patch(module,name,value):patched.append((module,name,getattr(module,name)));setattr(module,name,value)
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/'fresh.sqlite'
        def export(name,data):
            p=Path(directory)/(name+'_'+digest(data)+'.json');p.write_text(json.dumps(data));return str(p)
        for module in (auto,crt,core):
            patch(module,'DEFAULT_DB',path);patch(module,'immutable_export',export)
        patch(auto,'load',lambda *args:trace);patch(core,'load',lambda *args:trace)
        try:
            certificate=auto.run('3_1')
            assert certificate['stored_A_in_Ann_J']
            assert verifier.verify_payload(certificate,rebuild_geometry=False)['stored_A_in_Ann_J']
            assert auto.run('3_1')==certificate
            # A rejected witness is preserved under its own content identity.
            # It cannot occupy the verified slot or poison a later valid one.
            candidate={'stored_H':H,'left_multiplier':certificate['H_certificate']['R'],
                       'orbit_witness':certificate['H_certificate']['orbit_witness']}
            bad=copy.deepcopy(candidate);bad['left_multiplier'][0]='('+bad['left_multiplier'][0]+')+1'
            badpath=export('bad',bad)
            try:core.run('3_1',witness=badpath)
            except ValueError:pass
            else:raise AssertionError('accepted invalid witness')
            good=copy.deepcopy(candidate);good['left_multiplier']=['2*('+c+')' for c in good['left_multiplier']]
            second=core.run('3_1',witness=export('alternate_valid',good))
            assert second['task']!=certificate['task'] and second['stored_A_in_Ann_J']
            assert verifier.verify_payload(second,rebuild_geometry=False)['stored_A_in_Ann_J']
            assert core.run('3_1',witness=export('alternate_valid',good))==second
            # Replay must explicitly request each pinned revision, not 'best'.
            old=verifier.stored_operator
            def pinned(*args,**kwargs):
                assert kwargs.get('revision') is not None
                return old(*args,**kwargs)
            patch(verifier,'stored_operator',pinned)
            assert verifier.verify_payload(certificate,rebuild_geometry=False)['stored_A_in_Ann_J']
            with Store(path).connect() as db:
                assert db.execute("SELECT COUNT(*) FROM skein_bindings WHERE kind='coefficient'").fetchone()[0]>=8
        finally:
            for module,name,value in reversed(patched):setattr(module,name,value)
    print('PASS fresh complete automatic CRT certificate, independent pinned-revision replay, alternate valid witness, rejected-witness isolation and idempotent restart',flush=True)


if __name__=='__main__':check()
