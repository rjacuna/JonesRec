"""Shared family caching and a common typed production word in the API."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from jonesrec import Knot
from jonesrec._cache import ArtifactCache
from jonesrec.visualization._diagram_cache import family_binding
from jonesrec.peripheral_family import named_binding


def family():
    return {'rank':3,'presentation':[5,3],
            'designs':{s:{'diagram':{'instructions':[['block_loop',0,2]]},
                           'framing':0,'maximum_power':2} for s in ('U','V')},
            'cutouts':{},'family_enhancement':{'max_states':3113}}


class FamilyTests(unittest.TestCase):
    def test_named_family_loads_without_geometry_and_shares_sides(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'db.sqlite';k=Knot('4_1',operator_db=path)
            cache=ArtifactCache(path);cache.put('DIAGRAM_FAMILY',family_binding(k.name),{'rank':3})
            cache.put('NAMED_PERIPHERAL_FAMILY',named_binding(k),family())
            with patch('jonesrec._backend.call',side_effect=AssertionError('must use cache')):
                u=k.longitude(1).diagram();v=k.longitude_plus_meridian(2).diagram()
                self.assertIs(u,k.longitude(1).diagram())
                self.assertIs(u.family,v.family)
                self.assertEqual(u.split().instructions,u.instructions)
                self.assertIs(u,u.enhance())
                fresh=Knot('4_1',operator_db=path).longitude(1).diagram()
                self.assertEqual(fresh.instructions,u.instructions)


if __name__=='__main__':unittest.main()
