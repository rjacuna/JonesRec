"""Reproduce SQLite size failures cheaply, then verify fragmented recovery."""
import sqlite3,tempfile,unittest
from pathlib import Path
from contextlib import contextmanager
from copy import deepcopy
from skein_store import Store,canonical,digest
from skein_checkpoints import save_frontier,load_frontier,frontier_chunks

class LimitedStore(Store):
    @contextmanager
    def connect(self):
        with super().connect() as db:
            db.setlimit(sqlite3.SQLITE_LIMIT_LENGTH,8192)
            yield db

class Checkpoints(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory();self.addCleanup(self.temp.cleanup)
        self.store=LimitedStore(Path(self.temp.name)/'small.sqlite')
        self.states={((0,1,0,0),):{(i-100,0,0,0):i+1 for i in range(3000)},
                     ((0,1,1,0),):{(0,1,0,0):-7}}
    def test_sqlite_limit_and_exact_resume(self):
        legacy={'layer':4,'peak':2,'states':[[k,[[*m,c] for m,c in p.items()]] for k,p in self.states.items()]}
        with self.assertRaises(sqlite3.DataError):self.store.put('run','laurent_frontier',4,legacy)
        self.assertEqual(self.store.slots('run','laurent_frontier'),[])
        manifest=save_frontier(self.store,'run',4,2,self.states,max_chunk_bytes=2048,terms_per_fragment=100)
        self.assertGreater(manifest['chunk_count'],1)
        self.assertEqual(load_frontier(self.store,'run',manifest),self.states)
        with self.store.connect() as db:
            self.assertLessEqual(db.execute('SELECT max(length(CAST(payload AS BLOB))) FROM skein_objects').fetchone()[0],8192)
            count=db.execute('SELECT count(*) FROM skein_bindings').fetchone()[0]
        self.assertEqual(manifest,save_frontier(self.store,'run',4,2,self.states,max_chunk_bytes=2048,terms_per_fragment=100))
        with self.store.connect() as db:self.assertEqual(count,db.execute('SELECT count(*) FROM skein_bindings').fetchone()[0])
        for value in frontier_chunks(self.store,'run',manifest):
            self.assertLessEqual(len(canonical(value).encode()),2048)
        # Historical checkpoint format remains supported.
        small={'layer':1,'peak':1,'states':[[[],[[0,0,0,0,1]]]]}
        self.store.put('old','laurent_frontier',1,small)
        self.assertEqual(load_frontier(self.store,'old',small),{():{(0,0,0,0):1}})
    def test_interruption_keeps_last_completed_checkpoint(self):
        previous={():{(0,0,0,0):1}}
        save_frontier(self.store,'run',1,1,previous,max_chunk_bytes=2048)
        original=self.store.transact;calls=0
        def fail(assertions,_encoded=None):
            nonlocal calls
            if _encoded and any(kind=='laurent_frontier_piece' for task,kind,slot,payload in _encoded):
                calls+=1
                if calls==3:raise OSError('simulated disk failure')
            return original(assertions,_encoded=_encoded)
        self.store.transact=fail
        with self.assertRaises(OSError):save_frontier(self.store,'run',2,2,self.states,max_chunk_bytes=2048,terms_per_fragment=100)
        self.assertEqual(self.store.slots('run','laurent_frontier'),['1'])
        self.assertGreater(len(self.store.slots('run','laurent_frontier_piece')),1)
        self.store.transact=original
        manifest=save_frontier(self.store,'run',2,2,self.states,max_chunk_bytes=2048,terms_per_fragment=100)
        self.assertEqual(load_frontier(self.store,'run',manifest),self.states)
        # Chunk corruption, missing chunks and inconsistent manifests fail closed.
        for change in ('missing','count','duplicate'):
            bad=deepcopy(manifest)
            if change=='missing':bad['root']['hash']='missing'
            if change=='count':bad['term_count']+=1
            if change=='duplicate':
                index={'children':[bad['root'],bad['root']]}
                h=digest(index);self.store.put('run','laurent_frontier_index',h,index)
                bad['root']={'kind':'index','hash':h}
            with self.assertRaises(ValueError):load_frontier(self.store,'run',bad)
        remote=Store(Path(self.temp.name)/'copy.sqlite');remote.merge(self.store.path)
        self.assertEqual(load_frontier(remote,'run',remote.get('run','laurent_frontier',2)),self.states)
    def test_immutability_including_chunks(self):
        manifest=save_frontier(self.store,'run',2,2,self.states,max_chunk_bytes=2048,terms_per_fragment=100)
        value=next(frontier_chunks(self.store,'run',manifest));h=digest(value)
        with self.assertRaises(ValueError):self.store.put('run','laurent_frontier_piece',h,[])
        with self.assertRaises(ValueError):self.store.put('run','laurent_frontier',2,{})

if __name__=='__main__':unittest.main()
