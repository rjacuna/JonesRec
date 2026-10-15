"""A failed publication cannot leave a partial immutable result bundle."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from status import export_atomic


class Export(unittest.TestCase):
    def test_publication_failure_is_recoverable(self):
        with tempfile.TemporaryDirectory() as folder:
            target=Path(folder)/'results.gz'
            with patch('status.os.link',side_effect=OSError('interrupted publication')):
                with self.assertRaises(OSError):export_atomic(target,b'complete bytes')
            self.assertFalse(target.exists())
            self.assertEqual(list(Path(folder).iterdir()),[])
            export_atomic(target,b'complete bytes')
            export_atomic(target,b'complete bytes')
            with self.assertRaises(ValueError):export_atomic(target,b'conflicting bytes')
            self.assertEqual(target.read_bytes(),b'complete bytes')


if __name__=='__main__':unittest.main()
