import contextlib,hashlib,json,sqlite3,tempfile,time,unittest
from pathlib import Path
from checkpoint_export import export_generation,restore_files,run_bounded,S3Objects

class Objects:
    def __init__(self):self.data={};self.calls=[];self.fail=None
    def put(self,path,key,sha256,deadline=None):
        if self.fail is not None and len(self.calls)>=self.fail:raise OSError('lost connection')
        data=path.read_bytes()
        assert hashlib.sha256(data).hexdigest()==sha256
        if key in self.data:assert self.data[key]==data
        self.data[key]=data;self.calls.append(key)
    @contextlib.contextmanager
    def open(self,key):
        import io
        yield io.BytesIO(self.data[key])

def slow_export():
    time.sleep(3)
    return {}


def quick_export():
    return {'complete':True}


class ExportTests(unittest.TestCase):
    def test_s3_checksums_and_existing_object_conflict(self):
        import base64
        from types import SimpleNamespace
        class Missing(Exception):
            response={'Error':{'Code':'404'}}
        class Client:
            exceptions=SimpleNamespace(ClientError=Missing)
            def __init__(self):self.objects={};self.writes=0;self.race=False
            def head_object(self,**kw):
                if kw['Key'] not in self.objects:raise Missing()
                return self.objects[kw['Key']]
            def put_object(self,**kw):
                assert kw['IfNoneMatch']=='*'
                data=kw['Body'].read()
                if base64.b64encode(hashlib.sha256(data).digest()).decode()!=kw['ChecksumSHA256']:raise ValueError('checksum')
                self.objects[kw['Key']]={'ContentLength':len(data),'ChecksumSHA256':kw['ChecksumSHA256']};self.writes+=1
                if self.race:
                    error=Missing();error.response={'Error':{'Code':'PreconditionFailed'}}
                    raise error
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'chunk';path.write_bytes(b'data');sha=hashlib.sha256(b'data').hexdigest()
            client=Client();objects=S3Objects(client,'bucket','prefix')
            objects.put(path,'chunk',sha);objects.put(path,'chunk',sha)
            self.assertEqual(client.writes,1)
            raced=Client();raced.race=True
            S3Objects(raced,'bucket','prefix').put(path,'chunk',sha)
            client.objects['prefix/chunk']['ContentLength']=99
            with self.assertRaises(ValueError):objects.put(path,'chunk',sha)

    def test_export_memory_does_not_scale_with_file_size(self):
        import tracemalloc
        class DiscardingObjects:
            def put(self,path,key,sha256,deadline=None):
                from checkpoint_export import file_sha256
                if file_sha256(path)!=sha256:raise ValueError('hash mismatch')
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'root';root.mkdir()
            with (root/'large').open('wb') as f:f.truncate(32*2**20)
            tracemalloc.start()
            try:
                export_generation({'r':root},Path(tmp)/'stage',DiscardingObjects(),chunk_bytes=2**20)
                peak=tracemalloc.get_traced_memory()[1]
            finally:tracemalloc.stop()
            self.assertLess(peak,8*2**20)

    def test_export_process_deadline(self):
        self.assertEqual(run_bounded(quick_export,(),time.time()+5),{'complete':True})
        start=time.time()
        with self.assertRaises(TimeoutError):run_bounded(slow_export,(),time.time()+0.2)
        self.assertLess(time.time()-start,2)

    def test_chunked_sqlite_roundtrip_and_retry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'root';root.mkdir();(root/'large').write_bytes(bytes(range(255))*400)
            db=sqlite3.connect(root/'work.sqlite');db.execute('pragma journal_mode=wal');db.execute('create table test(n)');db.execute('insert into test values(37)');db.commit()
            objects=Objects();objects.fail=1
            with self.assertRaises(OSError):export_generation({'results':root},Path(tmp)/'stage',objects,chunk_bytes=4096)
            self.assertFalse(any(k.startswith('manifests/') for k in objects.calls))
            objects.fail=None
            receipt=export_generation({'results':root},Path(tmp)/'stage',objects,chunk_bytes=4096)
            self.assertTrue(receipt['remote_verified']);self.assertEqual(objects.calls[-1],receipt['manifest_key'])
            manifest=json.loads(objects.data[receipt['manifest_key']]);dest=Path(tmp)/'restore'
            restore_files(manifest,dest,objects.open);restore_files(manifest,dest,objects.open)
            self.assertEqual((dest/'results/large').read_bytes(),(root/'large').read_bytes())
            with contextlib.closing(sqlite3.connect(dest/'results/work.sqlite')) as check:self.assertEqual(check.execute('select n from test').fetchone(),(37,))
            db.close()
            objects.data[next(k for k in objects.data if k.startswith('chunks/'))]=b'corrupt'
            with self.assertRaises(ValueError):restore_files(manifest,Path(tmp)/'corrupt',objects.open)
    def test_deadline_and_unsafe_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'root';root.mkdir();(root/'data').write_text('x')
            objects=Objects()
            with self.assertRaises(TimeoutError):export_generation({'r':root},Path(tmp)/'stage',objects,deadline=time.time()-1)
            self.assertEqual(objects.calls,[])
            with self.assertRaises(ValueError):restore_files({'schema':'jonesrec-chunked-export-v1','files':[{'path':'../escaped'}]},Path(tmp)/'restore',objects.open)
            with self.assertRaises(ValueError):export_generation({'r':root},root/'stage',objects)

if __name__=='__main__':unittest.main()
