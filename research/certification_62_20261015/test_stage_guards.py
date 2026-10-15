import json,sys,tempfile,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'twobridge'))
from skein_store import Store
from stage_guards import require_u_and_h

class PublicationOrder(unittest.TestCase):
    def test_v_waits_for_both_immutable_facts_and_matching_exports(self):
        with tempfile.TemporaryDirectory() as d:
            store=Store(Path(d)/'state.sqlite')
            with self.assertRaises(ValueError):require_u_and_h(store,'run',d)
            u={'matrix':[['1']]};h={'certificate':{'checked':True}}
            store.put('run','matrix','U',u);(Path(d)/'U.json').write_text(json.dumps(u))
            with self.assertRaises(ValueError):require_u_and_h(store,'run',d)
            store.put('run','H_certificate',0,h)
            with self.assertRaises(ValueError):require_u_and_h(store,'run',d)
            (Path(d)/'H_certificate.json').write_text(json.dumps(h))
            require_u_and_h(store,'run',d)
            (Path(d)/'U.json').write_text('{}')
            with self.assertRaises(ValueError):require_u_and_h(store,'run',d)

if __name__=='__main__':unittest.main()
