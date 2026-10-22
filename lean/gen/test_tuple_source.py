import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_tuple_indices as C


class TupleSourceTests(unittest.TestCase):
    def test_current_source_matches(self):
        self.assertEqual(C.check()['backend_functions'], len(C.CALLS))

    def assert_mutation_rejected(self, before, after):
        with tempfile.TemporaryDirectory() as tmp:
            runtime = Path(tmp)
            for name in ('tuple_indices.py', 'generic.py', 'kernels.py', 'run.py', 'resident.py', 'native_transport.py'):
                shutil.copyfile(C.RUNTIME / name, runtime / name)
            source = runtime / 'tuple_indices.py'
            text = source.read_text()
            self.assertIn(before, text)
            source.write_text(text.replace(before, after, 1))
            with patch.object(C, 'RUNTIME', runtime):
                with self.assertRaisesRegex(ValueError, 'differs from proved contract'):
                    C.check()

    def test_rejects_off_by_one_splice(self):
        self.assert_mutation_rejected('state[position+1:]', 'state[position+2:]')

    def test_rejects_weakened_block_guard(self):
        self.assert_mutation_rejected('p+n > len(colors)', 'p+n > len(colors)+1')

    def test_rejects_added_index_assignment(self):
        self.assert_mutation_rejected('p, n = self.p, self.n', 'p, n = self.p, self.n\n        p += 1')


if __name__ == '__main__':
    unittest.main()
