"""Preserve compact receipts and end the session when its frozen queue finishes."""
import hashlib,json,shutil,subprocess,time
from pathlib import Path
import boto3
from botocore.config import Config
root=Path('/srv/jonesrec-benchmark/optimization_20261016')
while True:
 jobs=sorted((root/'jobs').glob('*.json'))
 if jobs and all((root/'results'/p.stem/'receipt.json').exists() for p in jobs):break
 time.sleep(5)
time.sleep(5)
subprocess.run(['systemctl','stop','jonesrec-optimization-monitor'],check=False)
subprocess.run(['/usr/bin/python3','/opt/jonesrec/summarize_optimization.py',str(root)],check=True)
control=root/'results/control';control.mkdir(exist_ok=True)
source_files={directory.name:{str(p.relative_to(directory)):hashlib.sha256(p.read_bytes()).hexdigest()
    for p in sorted(directory.rglob('*')) if p.is_file()}
    for directory in sorted((root/'sources').iterdir()) if directory.is_dir()}
(control/'source_manifests.json').write_text(json.dumps(source_files,indent=2)+'\n')
for name in ['initial_jobs','retired_jobs']:
 if (root/name).exists():shutil.copytree(root/name,control/name,dirs_exist_ok=True)
for name in ['optimization_session.py','optimization_monitor.py','summarize_optimization.py']:
 shutil.copyfile(Path('/opt/jonesrec')/name,control/name)
shutil.copyfile(__file__,control/'finalize_session.py')
(control/'release.json').write_text(json.dumps({'commit':'a5751ffe','deadline':1792168610,'input_bundle':'50cc0abebd38e9b5ec346d59738d4e79384494ff1f5e99ad426420c3067e76c0'},indent=2)+'\n')
try:
 s3=boto3.client('s3',region_name='us-west-2',config=Config(connect_timeout=5,read_timeout=20,retries={'max_attempts':2}))
 s3.upload_file(str(root/'results/compact_report.json'),'jonesrec-037997917226-usw2','optimization/20261016/compact_report.json',ExtraArgs={'ServerSideEncryption':'AES256'})
finally:
 (root/'finish').touch()
