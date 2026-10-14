"""Persistent Mathematica adapter. Never turn warnings or worker failures into exclusions."""
import hashlib
import json
import os
import signal
import shutil
import queue
import subprocess
import threading
from pathlib import Path
from .algebra import encode_op, decode, divide


class QHyper:
    def __init__(self, package=None, executable=None, timeout=None):
        self.package=Path(package or Path(__file__).parent/'vendor/qHyper.m').resolve()
        self.worker=Path(__file__).with_name('qhyper_worker.wl')
        self.timeout=timeout;self.process=None;self.diagnostics=[];self._closed=False
        self.identity={'package_sha256':hashlib.sha256(self.package.read_bytes()).hexdigest(),
                       'worker_sha256':hashlib.sha256(self.worker.read_bytes()).hexdigest()}
        self.executable=executable or shutil.which('WolframKernel') or '/Applications/Wolfram.app/Contents/MacOS/WolframKernel'
        self._start()

    def _start(self):
        import tempfile
        if self.process is not None:self._stop()
        self.directory=tempfile.TemporaryDirectory(prefix='jonesrec-qhyper-')
        self.rpc=Path(self.directory.name);self.counter=0;self.diagnostics=[]
        env=dict(os.environ,MINCERT_QHYPER_PACKAGE=str(self.package),MINCERT_RPC_DIR=str(self.rpc))
        self.process=subprocess.Popen([self.executable,'-script',str(self.worker)],env=env,start_new_session=True,
                                      stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
        process=self.process
        def errors():
            for line in process.stdout:
                if len(self.diagnostics)<100:self.diagnostics.append(line.rstrip())
        threading.Thread(target=errors,daemon=True).start()
        try:
            self.ready=self._wait(self.rpc/'ready.json')
            if self.ready.get('status')!='ready':raise RuntimeError(str(self.ready))
            old=self.identity.get('wolfram_version')
            if old is not None and old!=self.ready['version']:raise RuntimeError('Mathematica version changed on restart')
            self.identity['wolfram_version']=self.ready['version']
        except Exception:self._stop();raise

    def _wait(self,path):
        import time
        begin=time.monotonic()
        while not path.exists():
            if self.process.poll() is not None:raise RuntimeError('Mathematica exited: '+str(self.diagnostics))
            if self.timeout is not None and time.monotonic()-begin>self.timeout:raise TimeoutError('explicit Mathematica timeout')
            time.sleep(0.05)
        return json.loads(path.read_text())

    def search(self,P,mode='all'):
        if mode not in ('one','all'):raise ValueError('invalid qHyper search mode')
        if self._closed:return {'status':'open','reason':'worker explicitly closed'}
        if self.process is None or self.process.poll() is not None:
            try:self._start()
            except (TimeoutError,RuntimeError,OSError) as e:return {'status':'open','reason':str(e)}
        from .algebra import classical
        slice=classical(P)
        filter_request={'allowed':slice['linear_ratios']} if slice['horizontal'] else {}
        self.counter+=1;name=f'response-{self.counter:08d}.json'
        path=self.rpc/f'request-{self.counter:08d}.json';temp=path.with_suffix('.tmp')
        temp.write_text(json.dumps({'operator':encode_op(P),'response':name,'mode':mode,**filter_request}));temp.rename(path)
        try:result=self._wait(self.rpc/name)
        except (TimeoutError,RuntimeError) as e:
            self._stop();return {'status':'open','reason':str(e)}
        result['backend']=self.identity
        if not result.get('classes') and result.get('ratios'):
            result['status']='open';result['reason']='class capture missing'
        # Verify every returned basis ratio and every claimed rational class.
        try:
            from .algebra import sigma
            for a in result['ratios']:
                if divide(P,[-decode(a),1])[1]:raise ValueError('non-factor returned by qHyper')
            expected=set()
            for cls in result['classes']:
                a=decode(cls['base_ratio'])
                if not cls['basis']:raise ValueError('empty qHyper class')
                for r in cls['basis']:
                    r=decode(r);ratio=a*sigma(r)/r if r else None
                    if ratio is None or divide(P,[-ratio,1])[1]:raise ValueError('invalid qHyper class basis')
                    from .algebra import encode
                    expected.add(json.dumps(encode(ratio),sort_keys=True))
            actual={json.dumps(encode(decode(a)),sort_keys=True) for a in result['ratios']}
            if expected!=actual:raise ValueError('class capture differs from returned qHyper generating set')
        except (ValueError,KeyError,ZeroDivisionError) as e:
            result['status']='open';result['reason']=str(e)
        if result.get('classes'):
            from .factors import merge_classes
            result['classes']=merge_classes(result['classes'])
        return result

    def _stop(self):
        if self.process is not None:
            if self.process.poll() is None:
                (self.rpc/'stop').touch()
                try:self.process.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    os.killpg(self.process.pid,signal.SIGTERM)
                    try:self.process.wait(timeout=2)
                    except subprocess.TimeoutExpired:os.killpg(self.process.pid,signal.SIGKILL);self.process.wait()
            self.process.stdout.close()
        if hasattr(self,'directory'):self.directory.cleanup()
        self.process=None

    def close(self):
        self._closed=True
        self._stop()

    def __enter__(self):return self
    def __exit__(self,*args):self.close()
