"""Verify the portable compressed bundle against the live completed cache."""
import hashlib,json
from pathlib import Path
from matrix_inputs import load
H=Path(__file__).resolve().parent;path=H/'results.json.gz'
a,pa=load();b,pb=load(path)
assert a==b and pa==pb
result={'complete':True,'slides':len(a),'live_cache_equals_portable_bundle':True,
        'bundle_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'family':pa['family']}
target=H/'bundle_verification.json'
if target.exists():assert json.loads(target.read_text())==result
else:
    with target.open('x') as out:json.dump(result,out,indent=2)
print('VERIFIED portable bundle for',len(a),'slides')
