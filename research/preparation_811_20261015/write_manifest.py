"""Bind the completed result bundle to its reviewable code and audit files."""
import hashlib
import gzip
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import digest
import prepare_shared
from status import export_atomic

summary=json.loads((HERE/'summary.json').read_text())
if not summary['complete'] or summary['slides']!=52:
    raise ValueError('complete audited preparation required')
reports=json.loads(gzip.decompress((HERE/'results.json.gz').read_bytes()))
definition=next(r for r in reports if r['family']==summary['family'])
sources=definition['sources']
if prepare_shared.source_identity()!=sources:
    raise ValueError('current source differs from completed preparation')
snapshot={'schema':'preparation-source-snapshot-v1','source_sha256':digest(sources),'files':{}}
for name,sha in sorted(sources.items()):
    raw=(ROOT/'twobridge'/name).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=sha:raise ValueError('source changed while exporting')
    snapshot['files'][name]={'sha256':sha,'text':raw.decode('utf-8')}
export_atomic(HERE/'source_snapshot.json.gz',
              gzip.compress(json.dumps(snapshot,sort_keys=True).encode(),mtime=0))
tracked=subprocess.check_output(
    ['git','ls-files','twobridge/*.py','research/preparation_811_20261015'],
    cwd=ROOT,text=True).splitlines()
generated=['RESULTS.md','summary.json','results.json.gz','source_snapshot.json.gz','row_verification.json',
           'prefix_verification.json','migration_verification.json',
           'bundle_verification.json']
paths={ROOT/p for p in tracked}
paths.update(HERE/p for p in generated)
paths.update(HERE.glob('archive_receipts*.json'))
paths.discard(HERE/'MANIFEST.json')
files={}
for path in sorted(paths):
    raw=path.read_bytes()
    files[str(path.relative_to(ROOT))]={
        'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
manifest={'schema':'audited-preparation-manifest-v1',
          'family':summary['family'],'slides':52,
          'source_sha256':digest(sources),
          'files':files}
export_atomic(HERE/'MANIFEST.json',(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode())
print('VERIFIED artifact manifest:',len(files),'files',flush=True)
