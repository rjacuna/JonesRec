"""Create a small source/input bundle; exclude all historical result stores."""
import gzip,hashlib,json,subprocess,sys,tarfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]

def main():
    destination=Path(sys.argv[1]);inputs=Path(sys.argv[2]);files={}
    for directory in ['twobridge','skein','aj','deployment/aws_sage']:
        for p in (ROOT/directory).rglob('*'):
            if p.suffix not in ('.py','.sage') or '.ipynb_checkpoints' in p.parts:continue
            files[str(p.relative_to(ROOT))]=p
    files['inputs/frozen_inputs.json.gz']=inputs
    manifest={'schema':'jonesrec-benchmark-bundle-v1','git_revision':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
              'files':{name:hashlib.sha256(p.read_bytes()).hexdigest() for name,p in sorted(files.items())}}
    raw=json.dumps(manifest,sort_keys=True,indent=2).encode()
    with tarfile.open(destination,'w:gz') as tar:
        for name,p in sorted(files.items()):tar.add(p,arcname=name,recursive=False)
        import io
        info=tarfile.TarInfo('bundle_manifest.json');info.size=len(raw);info.mode=0o644;tar.addfile(info,io.BytesIO(raw))
    destination.with_suffix('.manifest.json').write_bytes(raw+b'\n')
    print(hashlib.sha256(destination.read_bytes()).hexdigest(),destination.stat().st_size)

if __name__=='__main__':main()
