import os
from pathlib import Path
import sqlite3
import tempfile
import threading
import unittest
from unittest.mock import patch

from checkpoint_retention import checkpoint_write,pin_checkpoint,publish_checkpoint
from skein_store import Store,digest
from skein_checkpoints import save_frontier,save_frontier_stream,load_frontier,latest_frontier


class RetentionTests(unittest.TestCase):
    def setUp(self):
        self.folder=tempfile.TemporaryDirectory();self.addCleanup(self.folder.cleanup)
        self.path=Path(self.folder.name)/'store.sqlite';self.store=Store(self.path)
        self.env=patch.dict(os.environ,{'JONESREC_CHECKPOINT_RETENTION':'latest'})
        self.env.start();self.addCleanup(self.env.stop)

    def packed(self,layer,value):
        with checkpoint_write(self.store,'task'):
            sha=digest(value);self.store.put('task','packed_piece',sha,value)
            publish_checkpoint(self.store,'task','packed_commit',layer,
                               {'layer':layer,'chunks':[sha],'states':1})
        return sha

    def test_latest_only_reclaims_payload_and_keeps_immutable_facts(self):
        self.store.put('task','input',0,{'keep':'input'})
        old=self.packed(1,['old'*200000]);before=self.path.stat().st_size
        new=self.packed(2,['new'])
        self.assertEqual(self.store.slots('task','packed_commit'),['2'])
        self.assertIsNone(self.store.get('task','packed_piece',old))
        self.assertEqual(self.store.get('task','packed_piece',new),['new'])
        self.assertLess(self.path.stat().st_size,before//2)
        self.assertEqual(self.store.get('task','input',0),{'keep':'input'})
        with self.store.connect() as db:
            self.assertEqual(db.execute('PRAGMA auto_vacuum').fetchone()[0],2)
            with self.assertRaises(sqlite3.IntegrityError):db.execute('DELETE FROM skein_bindings')
            for raw, in db.execute('SELECT payload FROM skein_transactions'):
                import json
                for task,kind,slot,h in json.loads(raw)['assertions']:
                    self.assertEqual(db.execute('SELECT object_hash FROM skein_bindings WHERE task=? AND kind=? AND slot=?',(task,kind,slot)).fetchone(),(h,))

    def test_failure_does_not_publish_or_retire(self):
        self.packed(1,['old'])
        with self.assertRaises(ValueError):publish_checkpoint(self.store,'task','packed_commit',2,
            {'layer':2,'chunks':['missing'],'states':1})
        self.assertEqual(self.store.slots('task','packed_commit'),['1'])

    def test_shared_objects_and_explicit_pins_survive(self):
        old=self.packed(1,['shared']);pin_checkpoint(self.store,'task','packed_commit',1,'migration proof')
        self.packed(2,['shared']);self.packed(3,['latest'])
        self.assertEqual(self.store.slots('task','packed_commit'),['1','3'])
        self.assertEqual(self.store.get('task','packed_piece',old),['shared'])

    def test_all_opt_in(self):
        with patch.dict(os.environ,{'JONESREC_CHECKPOINT_RETENTION':'all'}):
            self.packed(1,['one']);self.packed(2,['two'])
        self.assertEqual(self.store.slots('task','packed_commit'),['1','2'])

    def test_scalar_wrapper_failure_keeps_previous_complete_generation(self):
        states={():{(0,0,0,0):1}}
        first=save_frontier(self.store,'task',1,1,states,retain=False)
        publish_checkpoint(self.store,'task','checkpoint_commit',1,{'frontier_sha256':digest(first)})
        save_frontier(self.store,'task',2,1,states,retain=False)
        with self.assertRaises(ValueError):
            publish_checkpoint(self.store,'task','checkpoint_commit',2,{'frontier_sha256':'bad'})
        self.assertEqual(self.store.slots('task','checkpoint_commit'),['1'])
        self.assertIsNotNone(self.store.get('task','laurent_frontier',1))

    def test_shared_piece_is_not_removed(self):
        shared=self.packed(1,['shared'])
        other=digest(['other']);self.store.put('task','packed_piece',other,['other'])
        publish_checkpoint(self.store,'task','packed_commit',2,
            {'layer':2,'chunks':[shared,other],'states':2})
        self.assertEqual(self.store.get('task','packed_piece',shared),['shared'])
        self.assertEqual(self.store.slots('task','packed_commit'),['2'])

    def test_laurent_stream_and_memory_share_latest_policy(self):
        states={():{(0,0,0,0):1}}
        save_frontier(self.store,'task',1,1,states)
        save_frontier_stream(self.store,'task',2,1,1,[([] ,[[0,0,0,0,2]])])
        self.assertEqual(self.store.slots('task','laurent_frontier'),[])
        layer,meta=latest_frontier(self.store,'task')
        self.assertEqual(layer,2);self.assertEqual(load_frontier(self.store,'task',meta),{():{(0,0,0,0):2}})

    def test_late_writer_cannot_retire_newer(self):
        self.packed(5,['five']);self.packed(4,['four'])
        self.assertEqual(self.store.slots('task','packed_commit'),['5'])

    def test_checkpoint_lock_covers_piece_writes(self):
        held=threading.Event();release=threading.Event();entered=threading.Event()
        def first():
            with checkpoint_write(self.store,'task'):held.set();release.wait(5)
        def second():
            held.wait(5)
            with checkpoint_write(Store(self.path),'task'):entered.set()
        a=threading.Thread(target=first);b=threading.Thread(target=second)
        a.start();b.start();held.wait(5)
        self.assertFalse(entered.wait(.05));release.set();a.join();b.join()
        self.assertTrue(entered.is_set())


if __name__=='__main__':unittest.main()
