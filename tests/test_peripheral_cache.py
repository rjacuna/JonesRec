"""Durable peripheral artifacts: exact inputs, no repeated work, no partial publication."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch
from jonesrec import Knot
from jonesrec._cache import ArtifactCache


class PeripheralCacheTests(unittest.TestCase):
    def test_installed_api_outside_checkout(self):
        # A notebook does not have the legacy packages on sys.path. Launch a
        # fresh interpreter so the test runner's checkout imports cannot hide it.
        with tempfile.TemporaryDirectory() as directory:
            env=dict(os.environ)
            env.pop('PYTHONPATH',None)
            result=subprocess.run([sys.executable,'-c', '''
from unittest.mock import patch
import sys
from jonesrec import Knot
K = Knot('6_3', operator_db='operators.sqlite', workspace='.')
P = K.peripheral_operator('J', construction='legacy', timeout=120)
assert P.order() == 7
assert 'minimality' not in sys.modules
with patch('jonesrec._backend.call', side_effect=AssertionError('cache miss')):
    fresh = Knot('6_3', operator_db='operators.sqlite', workspace='.')
    assert fresh.peripheral_operator('J', construction='legacy').op() == P.op()
    assert fresh.U(construction='legacy').dimensions() == (7, 7)
'''],cwd=directory,env=env,capture_output=True,text=True,timeout=180)
            self.assertEqual(result.returncode,0,result.stdout+result.stderr)

    def test_concurrent_requests_compute_once_and_survive_reopening(self):
        with tempfile.TemporaryDirectory() as directory:
            path=Path(directory)/'operators.sqlite';calls=[]
            def compute():
                calls.append(1);time.sleep(.05)
                return {'U':[['1']],'V':[['2']]}
            def request(_):return ArtifactCache(path).compute('UV',{'input':1},compute)
            with ThreadPoolExecutor(2) as pool:results=list(pool.map(request,range(2)))
            self.assertEqual(results,[{'U':[['1']],'V':[['2']]}]*2)
            self.assertEqual(len(calls),1)
            self.assertEqual(ArtifactCache(path).compute('UV',{'input':1},compute),results[0])
            self.assertEqual(len(calls),1)
            self.assertIsNone(ArtifactCache(path).get('UV',{'input':2}))

    def test_failures_publish_nothing_and_conflicts_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            cache=ArtifactCache(Path(directory)/'operators.sqlite')
            def fail():raise RuntimeError('interrupted')
            with self.assertRaises(RuntimeError):cache.compute('P_J',{},fail)
            self.assertIsNone(cache.get('P_J',{}))
            cache.put('P_J',{}, {'coefficients':['1']})
            with self.assertRaises(ValueError):cache.put('P_J',{}, {'coefficients':['2']})
            with sqlite3.connect(cache.path) as db:
                db.execute("INSERT INTO peripheral_artifacts VALUES('P_C','{}','{}','wrong',0)")
            with self.assertRaisesRegex(ValueError,'checksum'):cache.get('P_C',{})

    def test_both_operators_and_matrices_load_without_workers(self):
        with tempfile.TemporaryDirectory() as directory:
            database=Path(directory)/'operators.sqlite'
            K=Knot('3_1',operator_db=database,workspace=directory)
            U,V=K.U(),K.V()
            PJ=K.peripheral_operator('J');PC=K.peripheral_operator('C')
            self.assertEqual(PJ(K.J(),1),0)
            self.assertEqual(PC(K.C(),0),0)
            self.assertEqual(PC.operator_class,'H')
            with patch('jonesrec._backend.call',side_effect=AssertionError('cache hit must not launch work')):
                fresh=Knot('3_1',operator_db=database,workspace=directory)
                self.assertEqual(fresh.U(),U);self.assertEqual(fresh.V(),V)
                self.assertEqual(fresh.peripheral_operator('J').op(),PJ.op())
                self.assertEqual(fresh.peripheral_operator('C').op(),PC.op())
            with sqlite3.connect(database) as db:
                self.assertEqual(dict(db.execute('SELECT kind,count(*) FROM peripheral_artifacts GROUP BY kind')),
                                 {'UV':1,'P_J':1,'P_C':1})

    def test_six_three_reuses_completed_exact_relation(self):
        with tempfile.TemporaryDirectory() as directory:
            database=Path(directory)/'operators.sqlite'
            K=Knot('6_3',operator_db=database,workspace=directory)
            P=K.peripheral_operator(construction="legacy",timeout=120)
            self.assertEqual(P.order(),7)
            self.assertEqual(P.metadata['derivation'],'completed exact empty-skein relation for these matrices')
            with patch('jonesrec._backend.call',side_effect=AssertionError('no fusion or elimination on cache hit')):
                fresh=Knot('6_3',operator_db=database,workspace=directory)
                self.assertEqual(fresh.U(construction="legacy").dimensions(),(7,7))
                self.assertEqual(fresh.peripheral_operator(construction="legacy").op(),P.op())


if __name__=='__main__':unittest.main()
