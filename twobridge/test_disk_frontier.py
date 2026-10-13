"""Disk memory bounds, arbitrary integers, cancellation and crash consistency."""
import json
from pathlib import Path
import subprocess
import sqlite3
import sys
import tempfile
import unittest

from disk_frontier import DiskFrontier, _import_fragments
from skein_checkpoints import save_frontier_stream, load_frontier, latest_frontier
from skein_store import Store


class DiskTests(unittest.TestCase):
    def test_invalid_limits_and_incomplete_layer(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'work.sqlite'
            with self.assertRaises(ValueError):DiskFrontier(path,{},chunk_terms=0)
            with DiskFrontier(path,{}) as disk:
                disk.initialize()
                with self.assertRaisesRegex(ValueError,'incompletely consumed'):disk.finish_layer()

    def test_atomic_batch_resume_and_arbitrary_precision(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'work.sqlite';big=10**100
            with DiskFrontier(path,{'input':1},chunk_terms=1) as disk:
                disk.initialize(fragments=[((),[[0,0,0,0,big],[1,0,0,0,-big],[2,0,0,0,7]])])
                first=disk.batch()
                disk.add_batch(first,[('[]',(0,0,0,0),big)])
                second=disk.batch()
                def broken():
                    yield '[]',(0,0,0,0),-big
                    raise InterruptedError('interrupted in batch')
                with self.assertRaises(InterruptedError):disk.add_batch(second,broken())
                self.assertEqual(disk.batch(),second)
                self.assertEqual(disk.counts(1),(1,1))
            with DiskFrontier(path,{'input':1},chunk_terms=7) as disk:
                rows=disk.batch();self.assertEqual(len(rows),2)
                disk.add_batch(rows,[('[]',(0,0,0,0),-big),('[]',(1,0,0,0),7)])
                self.assertEqual(disk.batch(),[])
                self.assertEqual(disk.finish_layer(),(1,1))
                self.assertEqual(list(disk.fragments()),[([],[[1,0,0,0,7]])])
                self.assertEqual(disk.get('layer'),1)
            with self.assertRaisesRegex(ValueError,'identity mismatch'):
                DiskFrontier(path,{'input':2})

    def test_hard_exit_keeps_only_committed_batch(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'work.sqlite'
            code='''
import os,sys
from disk_frontier import DiskFrontier
d=DiskFrontier(sys.argv[1],{'input':1},chunk_terms=1)
d.initialize(fragments=[((),[[0,0,0,0,3],[1,0,0,0,5]])])
d.add_batch(d.batch(),[('[]',(0,0,0,0),3)])
d.db.execute("INSERT INTO terms VALUES (1,'[]',9,0,0,0,'99')")
os._exit(17)
'''
            result=subprocess.run([sys.executable,'-c',code,str(path)])
            self.assertEqual(result.returncode,17)
            with DiskFrontier(path,{'input':1},chunk_terms=1) as disk:
                self.assertEqual(disk.counts(1),(1,1))
                rows=disk.batch();self.assertEqual(rows[0][1],1)
                disk.add_batch(rows,[('[]',(0,0,0,0),5)])
                disk.finish_layer()
                self.assertEqual(list(disk.fragments()),[([],[[0,0,0,0,8]])])

    def test_large_single_polynomial_stream_and_checkpoint(self):
        with tempfile.TemporaryDirectory() as directory:
            store=Store(Path(directory)/'facts.sqlite')
            n=12000
            with DiskFrontier(Path(directory)/'work.sqlite',{'input':1},chunk_terms=63,cache_mib=1) as disk:
                disk.initialize(fragments=(((),[[i,0,0,0,10**50+i]]) for i in range(n)))
                count=0
                while True:
                    rows=disk.batch()
                    if not rows:break
                    self.assertLessEqual(len(rows),63)
                    disk.add_batch(rows,((r[0],tuple(r[1:5]),int(r[5])) for r in rows),prime=101)
                    count+=len(rows)
                self.assertEqual(count,n)
                states,terms=disk.finish_layer()
                fragments=disk.fragments(41)
                manifest=save_frontier_stream(store,'test',1,1,states,fragments,max_chunk_bytes=1024)
                self.assertGreater(manifest['chunk_count'],64)  # multi-level indices
                result=load_frontier(store,'test',manifest)
                expected={(i,0,0,0):(10**50+i)%101 for i in range(n) if (10**50+i)%101}
                self.assertEqual(result,{():expected})
                self.assertEqual(latest_frontier(store,'test'),(1,manifest))
                self.assertEqual(manifest['term_count'],terms)
                # The serialized checkpoint is independent of input batch size.
                self.assertEqual(save_frontier_stream(store,'test',1,1,states,disk.fragments(41),
                                                     max_chunk_bytes=1024),manifest)
                with store.connect() as db:
                    self.assertLessEqual(db.execute('SELECT max(length(payload)) FROM skein_objects').fetchone()[0],1024)

    def test_partial_import_and_checkpoint_do_not_publish(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'work.sqlite';store=Store(Path(directory)/'facts.sqlite')
            def broken():
                yield (),[[0,0,0,0,3]]
                raise InterruptedError('stop import')
            with DiskFrontier(path,{'input':1},chunk_terms=1) as disk:
                with self.assertRaises(InterruptedError):disk.initialize(fragments=broken())
                self.assertIsNone(disk.get('layer'))
                disk.initialize();self.assertEqual(disk.counts(),(1,1))
                with self.assertRaises(InterruptedError):
                    save_frontier_stream(store,'test',1,1,1,broken())
                self.assertEqual(latest_frontier(store,'test'),(0,None))
                with self.assertRaises(sqlite3.IntegrityError):
                    with DiskFrontier(Path(directory)/'duplicates.sqlite',{'input':1}) as other:
                        other.initialize(fragments=[((),[[0,0,0,0,1],[0,0,0,0,2]])])


if __name__=='__main__':
    unittest.main()
