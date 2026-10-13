"""Sage integration: exact values, both rings, both directions of resume."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from computation_resources import resources
from disk_frontier import DiskFrontier
from le_geometry import peripheral, as_curve
from k811_longitude_first_jet import basis
from u_laurent_engine import compile_diagram, evaluate as legacy
from longitude_laurent_engine import evaluate as longitude
from parallel_backend import parallel, ordered_map
from skein_store import Store
from certification_progress import attempt


class DiskLaurentTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spec,_=compile_diagram([as_curve(peripheral(5,3,0)[0])]+basis(1),r3=200,beam=50)

    def test_exact_modes_and_machine_settings_do_not_change_results(self):
        for engine,options in ((legacy,{}),(longitude,{'merge_meridians':False}),
                               (longitude,{'merge_meridians':True})):
            for prime in (None,101):
                with self.subTest(engine=engine.__module__,options=options,prime=prime):
                    expected,stats=engine(self.spec,prime=prime,**options)
                    with tempfile.TemporaryDirectory() as directory:
                        store=Store(Path(directory)/'facts.sqlite')
                        with resources(frontier_storage='disk',frontier_chunk_terms=3,frontier_cache_mib=1):
                            with attempt(store):
                                actual,disk_stats=engine(self.spec,store,'run',prime=prime,checkpoint_every=1,**options)
                        self.assertEqual(actual,expected);self.assertEqual(disk_stats,stats)
                        with resources(frontier_storage='disk',frontier_chunk_terms=71,frontier_cache_mib=2):
                            self.assertEqual(engine(self.spec,store,'run',prime=prime,**options),(expected,stats))
                        # The ordinary backend can read a disk-mode checkpoint.
                        self.assertEqual(engine(self.spec,store,'run',prime=prime,**options),(expected,stats))

    def test_import_existing_frontier_and_partial_layer_resume(self):
        with tempfile.TemporaryDirectory() as directory:
            store=Store(Path(directory)/'facts.sqlite')
            expected,stats=longitude(self.spec)
            with self.assertRaises(RuntimeError):longitude(self.spec,store,'run',max_states=0)
            original=DiskFrontier.add_batch;calls=[]
            def interrupt_after_commit(disk,rows,contributions,prime=None):
                original(disk,rows,contributions,prime);calls.append(len(rows))
                if len(calls)==2:raise InterruptedError('injected after durable batch')
            with resources(frontier_storage='disk',frontier_chunk_terms=1,frontier_cache_mib=1):
                with patch.object(DiskFrontier,'add_batch',interrupt_after_commit):
                    with self.assertRaises(InterruptedError):longitude(self.spec,store,'run')
            self.assertEqual(len(calls),2)
            seen=[];batch=DiskFrontier.batch
            def observe(disk):
                seen.append(disk.get('cursor'));return batch(disk)
            with resources(frontier_storage='disk',frontier_chunk_terms=11,frontier_cache_mib=1):
                with patch.object(DiskFrontier,'batch',observe):
                    self.assertEqual(longitude(self.spec,store,'run'),(expected,stats))
            self.assertIsNotNone(seen[0])

    def test_parallel_columns_inherit_disk_settings_and_shards_merge(self):
        with tempfile.TemporaryDirectory() as directory:
            store=Store(Path(directory)/'facts.sqlite')
            expected=longitude(self.spec)[0]
            def work(index):
                return longitude(self.spec,store,'column-'+str(index),prime=101)[0]
            with resources(frontier_storage='disk',frontier_chunk_terms=17,frontier_cache_mib=1):
                with parallel(2,['columns','frontier']):
                    results=ordered_map('columns',work,[0,1],key='disk-integration')
            reduced={m:c%101 for m,c in expected.items() if c%101}
            self.assertEqual(results,[reduced,reduced])
            for i in (0,1):self.assertIsNotNone(store.get('column-'+str(i),'result',0))


if __name__=='__main__':unittest.main()
