import os
import subprocess
import sys
import unittest
from unittest.mock import patch

from computation_resources import Resources, resources, current_resources, process_tree, MemoryBudgetExceeded


class ResourceTests(unittest.TestCase):
    def test_options_and_scope(self):
        for kwargs in ({'memory_limit_gib':0},{'memory_limit_gib':float('nan')},
                       {'frontier_chunk_terms':0},{'frontier_cache_mib':0},{'memory_poll_seconds':None}):
            with self.assertRaises(ValueError):Resources(**kwargs)
        with resources(frontier_storage='disk',frontier_chunk_terms=7):
            self.assertEqual(current_resources().frontier_chunk_terms,7)
        self.assertEqual(current_resources().frontier_storage,'memory')
        with self.assertRaises(MemoryBudgetExceeded):
            with resources(memory_limit_gib=1e-8):pass

    def test_process_tree_aggregates_descendants(self):
        rows='10 1 100\n11 10 200\n12 11 300\n13 1 900\n14 10 10\n15 14 20\n'
        with patch('subprocess.check_output',return_value=rows):
            self.assertEqual(process_tree(10,exclude=(14,)),{10:102400,11:204800,12:307200})

    def test_guard_stops_real_child_allocation(self):
        # The parent remains small. Only its child crosses the aggregate budget.
        code='''
import subprocess,sys,time
from computation_resources import resources,MemoryBudgetExceeded,process_tree
limit=sum(process_tree(__import__('os').getpid()).values())/2**30+0.05
try:
    with resources(memory_limit_gib=limit,memory_poll_seconds=0.02):
        child=subprocess.Popen([sys.executable,'-c','import time; a=bytearray(100*1024*1024); time.sleep(30)'])
        try:child.wait()
        finally:
            child.terminate();child.wait()
except MemoryBudgetExceeded:
    print('GUARDED');sys.exit(86)
raise AssertionError('guard failed')
'''
        result=subprocess.run([sys.executable,'-c',code],capture_output=True,text=True,timeout=10)
        self.assertEqual(result.returncode,86,result.stderr)
        self.assertIn('GUARDED',result.stdout)
        self.assertIn('MEMORY GUARD',result.stderr)

    def test_guard_forces_exit_if_interrupt_is_ignored(self):
        code='''
import os,signal,time
from computation_resources import resources,process_tree
limit=sum(process_tree(os.getpid()).values())/2**30+0.05
signal.signal(signal.SIGINT,signal.SIG_IGN)
with resources(memory_limit_gib=limit,memory_poll_seconds=0.02):
    allocation=bytearray(100*1024*1024)
    time.sleep(30)
'''
        result=subprocess.run([sys.executable,'-c',code],capture_output=True,text=True,timeout=10)
        self.assertEqual(result.returncode,-9,result.stderr)
        self.assertIn('MEMORY GUARD',result.stderr)


if __name__=='__main__':unittest.main()
