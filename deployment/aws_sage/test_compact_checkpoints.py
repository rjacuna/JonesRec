import hashlib,json,sqlite3,tempfile,unittest
from pathlib import Path
from compact_checkpoints import compact_store
from skein_store import Store,digest


class CompactTests(unittest.TestCase):
    def test_latest_complete_dependencies_preserved_without_mutating_source(self):
        with tempfile.TemporaryDirectory() as d:
            src=Path(d)/'old.sqlite';dst=Path(d)/'new.sqlite';s=Store(src)
            s.put('t','input',0,{'spec':'frozen'})
            old=digest(['old']);new=digest(['new']);orphan=digest(['uncommitted'])
            for h,value in [(old,['old']),(new,['new']),(orphan,['uncommitted'])]:s.put('t','packed_piece',h,value)
            s.put('t','packed_commit',20,{'layer':20,'chunks':[old],'states':1})
            s.put('t','packed_commit',40,{'layer':40,'chunks':[new],'states':1})
            before=hashlib.sha256(src.read_bytes()).hexdigest()
            r=compact_store(src,dst);out=Store(dst)
            self.assertEqual(out.slots('t','packed_commit'),['40'])
            self.assertEqual(out.get('t','packed_piece',new),['new'])
            self.assertIsNone(out.get('t','packed_piece',old))
            self.assertIsNone(out.get('t','packed_piece',orphan))
            self.assertEqual(out.get('t','input',0),{'spec':'frozen'})
            self.assertEqual(hashlib.sha256(src.read_bytes()).hexdigest(),before)
            self.assertTrue(r['identical_retained_object_hashes'])
    def test_compact_pool_and_shared_dependencies(self):
        with tempfile.TemporaryDirectory() as d:
            src=Path(d)/'old.sqlite';dst=Path(d)/'new.sqlite';s=Store(src)
            for kind,value in [('compact_polynomial_piece',[[0,[]]]),('compact_state_piece',[['',0]])]:
                s.put('t',kind,digest(value),value)
            meta={'layer':3,'states':1,'representation':'compact-boundary-v1',
                  'polynomial_chunks':[digest([[0,[]]])],'state_chunks':[digest([['',0]])]}
            s.put('t','packed_commit',3,meta)
            compact_store(src,dst)
            self.assertEqual(Store(dst).get('t','packed_commit',3),meta)
    def test_missing_dependency_refuses_publication(self):
        with tempfile.TemporaryDirectory() as d:
            src=Path(d)/'old.sqlite';dst=Path(d)/'new.sqlite';s=Store(src)
            s.put('t','packed_commit',3,{'layer':3,'states':1,'chunks':['missing']})
            with self.assertRaises(ValueError):compact_store(src,dst)
            self.assertFalse(dst.exists())
    def test_no_complete_checkpoint_keeps_inputs_but_not_orphans(self):
        with tempfile.TemporaryDirectory() as d:
            src=Path(d)/'old.sqlite';dst=Path(d)/'new.sqlite';s=Store(src)
            s.put('t','input',0,{'spec':'restart at zero'})
            piece=['unfinished'];s.put('t','packed_piece',digest(piece),piece)
            result=compact_store(src,dst);out=Store(dst)
            self.assertEqual(result['checkpoints'],[])
            self.assertEqual(out.get('t','input',0),{'spec':'restart at zero'})
            self.assertIsNone(out.get('t','packed_piece',digest(piece)))


if __name__=='__main__':unittest.main()
