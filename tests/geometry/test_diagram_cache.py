"""Completed diagram lookups across independent objects and named knots."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from jonesrec import Knot,Diagram
from jonesrec.visualization._diagram_cache import ArtifactCache,family_binding,named_binding
from jonesrec.peripheral_family import named_binding as native_binding
def family():
    return {'rank':3,'presentation':[5,3],
            'designs':{s:{'diagram':{'instructions':[['block_loop',0,2]]}} for s in ('U','V')},
            'cutouts':{}}


class DiagramCacheTests(unittest.TestCase):
    def setUp(self):
        self.directory=tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.database=Path(self.directory.name)/'operators.sqlite'
        self.spec={'edges':[],'loops':[[1,1]],'factor':[[0,0,0,0,1]],'order':[]}
        self.value={'spec':self.spec,'enhancement':{'source_spec':self.spec}}

    def test_enhance_is_cached_across_fresh_diagram_objects(self):
        with patch('jonesrec._backend.call',return_value=self.value) as worker:
            first=Diagram(self.spec,database=self.database).enhance()
            second=Diagram(self.spec,database=self.database).enhance()
            worker.assert_called_once()
        self.assertEqual(first.spec,second.spec)
        self.assertIs(first.enhance(),first)

    def test_named_cached_diagram_needs_no_geometry_or_optimizer(self):
        k=Knot('4_1',operator_db=self.database)
        cache=ArtifactCache(self.database)
        cache.put('DIAGRAM_FAMILY',family_binding(k.name),{'rank':3})
        cache.put('NAMED_PERIPHERAL_FAMILY',native_binding(k),family())
        with patch('jonesrec._backend.call',side_effect=AssertionError('must use the database')):
            fresh=Knot('4_1',operator_db=self.database)
            self.assertEqual(fresh.basis_length(),3)
            diagram=fresh.longitude_plus_meridian(2).diagram()
            self.assertEqual(diagram.instructions,[['block_loop',0,2]])
            self.assertIs(diagram.enhance(),diagram)

    def test_named_cache_miss_computes_once_then_new_knot_looks_up(self):
        k=Knot('4_1',operator_db=self.database)
        ArtifactCache(self.database).put('DIAGRAM_FAMILY',family_binding(k.name),{'rank':3})
        calls=[]
        def worker(operation,payload,**options):
            calls.append(operation)
            if operation=='two_bridge_status':return {'two_bridge':True}
            if operation=='diagram_geometry':return {'presentation':[5,3],'basis':[]}
            if operation=='peripheral_connectivity':return self.spec
            if operation=='enhance_peripheral_family':return family()
            raise AssertionError(operation)
        with patch('jonesrec._backend.call',side_effect=worker):
            first=k.longitude(0).diagram()
            fresh=Knot('4_1',operator_db=self.database).longitude(0).diagram()
        self.assertEqual(calls,['two_bridge_status','diagram_geometry','enhance_peripheral_family'])
        self.assertEqual(first.instructions,fresh.instructions)


if __name__=='__main__':unittest.main()
