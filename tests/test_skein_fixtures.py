"""Small exact regression checks for the bundled skein inputs."""
import json
import sqlite3
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))

from skein import bridgepres
from jonesrec import Knot
from jonesrec.api import _stored_laurent


class SkeinFixtures(unittest.TestCase):
    def test_bundled_and_learned_bridge_presentations(self):
        bundle = bridgepres.bundled_presentations()
        with TemporaryDirectory() as folder, patch.object(bridgepres,'CACHE',Path(folder)/'jonesrec.sqlite'):
            self.assertEqual(bridgepres.bridge_presentation('9_42'),bundle['9_42'])
            self.assertFalse(bridgepres.CACHE.exists())
            fixture = bundle['9_42']
            self.assertEqual(bridgepres._remember('sample',fixture),fixture)
            self.assertEqual(bridgepres._remember('sample',bundle['8_15']),fixture)
            with sqlite3.connect(bridgepres.CACHE) as db:
                with self.assertRaises(sqlite3.IntegrityError):
                    db.execute('DELETE FROM bridge_presentations WHERE knot=?',('sample',))

    def test_figure_eight_matches_stored_exact_fixture(self):
        fixture = ROOT/'skein/fixtures/4_1_cjones.json'
        values = json.loads(fixture.read_text())['values']
        with TemporaryDirectory() as folder:
            jones = Knot('4_1',database=Path(folder)/'absent.sqlite').J()
            for n in (2,3,4):
                self.assertEqual(jones(n),_stored_laurent(values[str(n)]['J_normalised_q']))


if __name__ == '__main__':
    unittest.main()
