"""Even the small trefoil system automatically uses CRT, never QQ kernel solve."""
import json
import tempfile
from pathlib import Path
import automate_stored_annihilation as auto
import annihilation_orbit_crt as crt
from annihilation_trace import ForwardTrace,ore_product
from certify_stored_annihilation import source_hashes
from skein_store import Store,digest
from trefoil_pipeline import ROOT


def check():
    records=[json.loads(p.read_text()) for p in (ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json')]
    original=next(d for d in records if d['design']['stored_H']['revision']==332)
    trace=original['design']['trace'];Hstored=original['design']['stored_H'];Astored=original['design']['stored_A']
    S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
    H=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in Hstored['coefficients'] if b==i)
       for i in range(Hstored['order']+1)]
    old=(auto.DEFAULT_DB,auto.load,auto.stored_operator,auto.certify,crt.DEFAULT_DB,crt.immutable_export,auto.immutable_export)
    with tempfile.TemporaryDirectory() as directory:
        path=Path(directory)/'auto.sqlite';store=Store(path)
        auto.DEFAULT_DB=crt.DEFAULT_DB=path
        auto.load=lambda *args:trace
        auto.stored_operator=lambda knot,kind:Hstored if kind=='C' else Astored
        crt.immutable_export=lambda name,data:name+'_'+digest(data)[:16]
        def export(name,data):
            p=Path(directory)/(name+'_'+digest(data)+'.json');p.write_text(json.dumps(data));return str(p)
        auto.immutable_export=export
        def check_witness(*args, **kwargs):
            assert kwargs == {'H_revision':Hstored['revision'],'A_revision':Astored['revision']}
            R=list(map(S.K,json.loads(Path(args[4]).read_text())['left_multiplier']))
            assert S.observe(ore_product(R,H,S.shift,S.K(0)))==0
            return list(map(str,R))
        auto.certify=check_witness
        try:
            R=auto.run('3_1')
            assert R and auto.run('3_1')==R
            with store.connect() as db:
                images=db.execute("SELECT COUNT(*) FROM skein_bindings WHERE kind='coefficient'").fetchone()[0]
            assert images>=8, 'small-system automation bypassed CRT'
        finally:
            auto.DEFAULT_DB,auto.load,auto.stored_operator,auto.certify,crt.DEFAULT_DB,crt.immutable_export,auto.immutable_export=old
    print('PASS fresh small-knot automation uses symbolic CRT and reuses its checked witness',flush=True)


if __name__=='__main__':check()
