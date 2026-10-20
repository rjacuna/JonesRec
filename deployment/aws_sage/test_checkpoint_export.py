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
    def test_excludes_resident_shuffle_but_preserves_checkpoint_dependencies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'root';root.mkdir()
            excluded=['resident-left/resident/shuffle/6/0-1.bin',
                      'resident-only/resident/shuffle/2/6-6.tmp',
                      'nested/.jonesrec-ipc/transport.bin']
            retained=['resident-left/resident/actors/0/checkpoints/head.json',
                      'resident-left/resident/actors/0/source/resident.py',
                      'resident-left/resident/U-left.manifest.json',
                      'resident-right/result.json','inputs/shuffle/real-input.json']
            for name in excluded+retained:
                path=root/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(name)
            objects=Objects()
            receipt=export_generation({'run':root},Path(tmp)/'stage',objects)
            manifest=json.loads(objects.data[receipt['manifest_key']])
            self.assertEqual({r['path'] for r in manifest['files']},{'run/'+p for p in retained})
            destination=Path(tmp)/'restore';restore_files(manifest,destination,objects.open)
            for p in retained:self.assertEqual((destination/'run'/p).read_text(),p)

    def test_s3_checksums_and_existing_object_conflict(self):
        import base64
        from types import SimpleNamespace
        class Missing(Exception):
            response={'Error':{'Code':'404'}}
        class Client:
            exceptions=SimpleNamespace(ClientError=Missing)
            meta=SimpleNamespace(service_model=SimpleNamespace(operation_model=lambda name:
                SimpleNamespace(input_shape=SimpleNamespace(members={'IfNoneMatch':None}))))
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

    def test_real_sdk_legacy_conditional_header_signing_and_restore(self):
        """Use the actual SDK serializer/signer; intercept only HTTP transport."""
        try:
            import boto3
            from botocore.config import Config
            from botocore.awsrequest import AWSResponse
        except ImportError:
            self.skipTest('install boto3 to exercise the SDK compatibility path')
        import base64,io
        from urllib.parse import urlsplit
        class Raw(io.BytesIO):
            def stream(self,amt=None,decode_content=False):
                while data:=self.read(amt or 1024):yield data
        client=boto3.client('s3',region_name='us-west-2',
            aws_access_key_id='test',aws_secret_access_key='test',
            endpoint_url='https://s3.test.invalid',
            config=Config(signature_version='s3v4',retries={'max_attempts':0}))
        # Exercise the old-model path on new SDKs as well. With boto3 1.26.76
        # the member is already absent, reproducing the failed host runtime.
        client.meta.service_model.operation_model('PutObject').input_shape.members.pop('IfNoneMatch',None)
        data={};requests=[]
        def transport(request,**kwargs):
            path=urlsplit(request.url).path;requests.append(request)
            if request.method=='PUT':
                if path in data:
                    return AWSResponse(request.url,412,{},Raw(b'<Error><Code>PreconditionFailed</Code></Error>'))
                body=request.body.read() if hasattr(request.body,'read') else request.body
                data[path]=body
            elif path not in data:
                return AWSResponse(request.url,404,{},Raw(b''))
            body=data[path]
            headers={'Content-Length':str(len(body)),
                'x-amz-checksum-sha256':base64.b64encode(hashlib.sha256(body).digest()).decode()}
            return AWSResponse(request.url,200,headers,Raw(body if request.method=='GET' else b''))
        client.meta.events.register('before-send.s3',transport)
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)/'root';root.mkdir();(root/'checkpoint').write_bytes(b'saved state')
            objects=S3Objects(client,'bucket','prefix')
            receipt=export_generation({'results':root},Path(tmp)/'stage',objects,chunk_bytes=4)
            count=len([r for r in requests if r.method=='PUT'])
            again=export_generation({'results':root},Path(tmp)/'stage',objects,chunk_bytes=4)
            self.assertEqual(receipt,again)
            self.assertEqual(count,len([r for r in requests if r.method=='PUT']))
            with objects.open(receipt['manifest_key']) as stream:manifest=json.load(stream)
            restore_files(manifest,Path(tmp)/'restore',objects.open)
            self.assertEqual((Path(tmp)/'restore/results/checkpoint').read_bytes(),b'saved state')
            puts=[r for r in requests if r.method=='PUT']
            for r in puts:
                self.assertEqual(r.headers['If-None-Match'],b'*')
                self.assertIn(b'if-none-match',r.headers['Authorization'])
            # The event handler must not leak into normal mutable status writes.
            client.put_object(Bucket='bucket',Key='status',Body=b'normal')
            self.assertNotIn('If-None-Match',requests[-1].headers)
            p=root/'checkpoint';sha=hashlib.sha256(p.read_bytes()).hexdigest()
            data['/bucket/prefix/conflict']=b'wrong'
            with self.assertRaises(ValueError):objects.put(p,'conflict',sha)
            # Race after HEAD: an identical winner is accepted, a different
            # winner fails checksum verification; no unconditional overwrite.
            original=client.head_object
            def miss_once(**kwargs):
                client.head_object=original
                raise client.exceptions.ClientError({'Error':{'Code':'404'}},'HeadObject')
            data['/bucket/prefix/race']=p.read_bytes();client.head_object=miss_once
            objects.put(p,'race',sha)
            self.assertEqual(data['/bucket/prefix/race'],p.read_bytes())
            data['/bucket/prefix/race']=b'wrong';client.head_object=miss_once
            with self.assertRaises(ValueError):objects.put(p,'race',sha)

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
