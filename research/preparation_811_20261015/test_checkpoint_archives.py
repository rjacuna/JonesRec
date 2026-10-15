import hashlib,json,tempfile,unittest,sys
from unittest.mock import patch
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store
from checkpoint_archives import compress_completed,read_store,restore_store
import checkpoint_archives
class Archives(unittest.TestCase):
    def test_round_trip_and_restore(self):
        with tempfile.TemporaryDirectory() as folder:
            p=Path(folder)/'case.sqlite';s=Store(p);value={'coefficients':[1,-7,2**150],'payload':'abcdef'*10000};s.put('t','result',0,value)
            expected=hashlib.sha256(p.read_bytes()).hexdigest();receipt=compress_completed(p)
            self.assertFalse(p.exists());self.assertEqual(receipt['sha256'],expected)
            with read_store(p) as copy:self.assertEqual(copy.get('t','result',0),value)
            self.assertFalse(p.exists());restore_store(p);self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(),expected)
            restore_store(p);self.assertEqual(Store(p).get('t','result',0),value)
    def test_corrupt_manifest_and_active_wal_fail_closed(self):
        with tempfile.TemporaryDirectory() as folder:
            p=Path(folder)/'case.sqlite';s=Store(p);s.put('t','result',0,{'x':1})
            wal=Path(str(p)+'-wal');wal.write_text('active')
            with self.assertRaises(ValueError):compress_completed(p)
            self.assertTrue(p.exists());wal.unlink();compress_completed(p)
            manifest=Path(str(p)+'.archive.json');m=json.loads(manifest.read_text());m['sha256']='bad';manifest.write_text(json.dumps(m))
            with self.assertRaises(ValueError):
                with read_store(p):pass
            with self.assertRaises(ValueError):restore_store(p)
            self.assertFalse(p.exists())
            self.assertEqual(list(Path(folder).glob('*.tmp')),[])
    def test_interruption_after_archive_before_receipt(self):
        with tempfile.TemporaryDirectory() as folder:
            p=Path(folder)/'case.sqlite';Store(p).put('t','result',0,{'x':7})
            with patch.object(checkpoint_archives,'_publish',side_effect=OSError('interrupted')):
                with self.assertRaises(OSError):compress_completed(p)
            self.assertTrue(p.exists());self.assertTrue(Path(str(p)+'.gz').exists())
            compress_completed(p)
            with read_store(p) as store:self.assertEqual(store.get('t','result',0),{'x':7})
if __name__=='__main__':unittest.main()
