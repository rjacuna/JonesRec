"""Durable, checksummed completed peripheral artifacts in the operator database."""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import sqlite3
import time


def canonical(value):
    from ._backend import json_data
    return json.dumps(json_data(value),sort_keys=True,separators=(',',':'))


def digest(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


def implementation(stage):
    from ._backend import root
    checkout=root()
    names=['jonesrec/_worker.py','jonesrec/_algebra.py','jonesrec/_geometry.py']
    if stage=='UV':
        names+=['twobridge/certify_knot.sage','twobridge/fusion_certification.py',
                'twobridge/production_geometry.py','twobridge/punctured_fusion.py',
                'twobridge/peripheral_cutouts.py','twobridge/tangle_words.py',
                'twobridge/relative_tangle.py','twobridge/marked_pickup.py',
                'twobridge/le_geometry.py','twobridge/slide_geometry.py']
        names += [str(p.relative_to(checkout)) for p in
                  (checkout/'twobridge/symbolic_fusion_runtime').glob('*.py') if not p.name.startswith('test_')]
    else:
        names+=['twobridge/figure_eight_pipeline.py','twobridge/annihilation_trace.py',
                'twobridge/newton_trace_intertwiner.py','twobridge/annihilation_inputs.py']
    names+=['twobridge/q_peripheral.py']
    return {name:hashlib.sha256((checkout/name).read_bytes()).hexdigest() for name in sorted(names)}


def matrix_binding(payload):
    from ._backend import root
    receipt=payload.get('receipt')
    receipt_hash=hashlib.sha256(Path(receipt).read_bytes()).hexdigest() if receipt else None
    if receipt is None and payload['descriptor']['type']=='name':
        # Bind built-in receipts by their bytes as well as the knot descriptor.
        from ._receipts import DEFAULTS
        name=payload['descriptor']['name']
        if name in DEFAULTS:
            receipt_hash=hashlib.sha256((root()/'aj/data'/DEFAULTS[name]).read_bytes()).hexdigest()
    binding={'schema':'peripheral-matrices-v1','descriptor':payload['descriptor'],
            'supplied':payload.get('supplied',{}),'receipt_sha256':receipt_hash,
            'independent_j2':payload.get('independent_j2'),'implementation':implementation('UV')}
    if payload.get('construction')=='section24':
        binding['construction']='section24'
        for name in ('twobridge/section24.py','twobridge/projection_genericity.py','twobridge/vertex_perturbation.py'):
            binding['implementation'][name]=hashlib.sha256((root()/name).read_bytes()).hexdigest()
    if payload.get('rebuild'):binding['rebuild']=True
    if payload.get('recovery')=='Q':binding['recovery']='Q'
    return binding


def operator_binding(payload):
    data=payload['matrices']
    binding={'schema':'peripheral-operator-v1','operator_class':payload.get('operator_class','A'),
            'knot':payload.get('descriptor',{}).get('name',data.get('geometry',{}).get('knot')),
            'matrices':data.get('artifact_key',digest(data)),
            'implementation':implementation('operator')}
    if payload.get('recovery')=='Q':binding['recovery']='Q'
    return binding


class ArtifactCache:
    def __init__(self,path):
        self.path=Path(path).expanduser().resolve()

    def get(self,kind,binding):
        if not self.path.exists():return None
        with sqlite3.connect(self.path.as_uri()+'?mode=ro',uri=True) as db:
            if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='peripheral_artifacts'").fetchone() is None:return None
            row=db.execute('SELECT payload,sha256 FROM peripheral_artifacts WHERE kind=? AND binding=?',
                           (kind,canonical(binding))).fetchone()
        if row is None:return None
        if hashlib.sha256(row[0].encode()).hexdigest()!=row[1]:raise ValueError('Peripheral database artifact checksum mismatch.')
        return json.loads(row[0])

    def put(self,kind,binding,value):
        self.path.parent.mkdir(parents=True,exist_ok=True)
        payload=canonical(value);sha=hashlib.sha256(payload.encode()).hexdigest()
        with sqlite3.connect(self.path,timeout=120) as db:
            db.executescript('''
            CREATE TABLE IF NOT EXISTS peripheral_artifacts (
              kind TEXT NOT NULL,binding TEXT NOT NULL,payload TEXT NOT NULL,
              sha256 TEXT NOT NULL,created REAL NOT NULL,PRIMARY KEY(kind,binding));
            CREATE TRIGGER IF NOT EXISTS peripheral_no_update BEFORE UPDATE ON peripheral_artifacts
              BEGIN SELECT RAISE(ABORT,'peripheral artifacts are immutable'); END;
            CREATE TRIGGER IF NOT EXISTS peripheral_no_delete BEFORE DELETE ON peripheral_artifacts
              BEGIN SELECT RAISE(ABORT,'peripheral artifacts are immutable'); END;
            ''')
            db.execute('INSERT OR IGNORE INTO peripheral_artifacts VALUES(?,?,?,?,?)',
                       (kind,canonical(binding),payload,sha,time.time()))
            row=db.execute('SELECT sha256 FROM peripheral_artifacts WHERE kind=? AND binding=?',
                           (kind,canonical(binding))).fetchone()
            if row[0]!=sha:raise ValueError('Conflicting completed peripheral artifact.')
        return value

    @contextmanager
    def lock(self,kind,binding):
        import fcntl
        directory=self.path.parent/(self.path.name+'.locks');directory.mkdir(parents=True,exist_ok=True)
        with (directory/(digest([kind,binding])+'.lock')).open('a+') as handle:
            fcntl.flock(handle,fcntl.LOCK_EX)
            try:yield
            finally:fcntl.flock(handle,fcntl.LOCK_UN)

    def compute(self,kind,binding,operation):
        with self.lock(kind,binding):
            old=self.get(kind,binding)
            if old is not None:return old
            return self.put(kind,binding,operation())
