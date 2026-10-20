"""Export a stopped run without starting its supervisor or compute container."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

import boto3
from botocore.config import Config

from checkpoint_export import S3Objects, export_generation


def save(path, value):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_suffix('.tmp')
    with temp.open('w') as stream:
        json.dump(value,stream,sort_keys=True,indent=2)
        stream.flush();os.fsync(stream.fileno())
    os.replace(temp,path)
    fd=os.open(path.parent,os.O_RDONLY)
    try:os.fsync(fd)
    finally:os.close(fd)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,required=True)
    parser.add_argument('--workspace',type=Path,required=True)
    parser.add_argument('--bucket',required=True)
    parser.add_argument('--prefix',required=True)
    parser.add_argument('--deadline',type=float,required=True)
    args=parser.parse_args()
    root=args.root.resolve();workspace=args.workspace.resolve()
    if workspace.is_relative_to(root):raise ValueError('workspace must be outside run root')
    # The operator must stop/mask Docker before running this tool. Refuse to
    # start it, and fail if a benchmark or coordinator is still present.
    for proc in Path('/proc').glob('[0-9]*/cmdline'):
        try:argv=proc.read_bytes().split(b'\0')
        except (FileNotFoundError,ProcessLookupError,PermissionError):continue
        if any(b'r8a_811_20261017/run' in a or a.endswith(b'/supervisor.py') or
               a.endswith(b'/cloud_benchmark_job.py') or a.endswith(b'/dockerd') for a in argv):
            raise RuntimeError('quiescent backup requires stopped compute and Docker')
    config=json.loads((root/'config.json').read_text())
    if config['bucket']!=args.bucket or config['prefix']!=args.prefix:
        raise ValueError('backup destination does not match run configuration')
    status={'state':'exporting','started':time.time(),'computation_restarted':False,
            'root':str(root),'bucket':args.bucket,'prefix':args.prefix,
            'local_durable':True,'remote_verified':False}
    receipt_path=workspace/'backup_status.json';save(receipt_path,status)
    client=boto3.client('s3',region_name='us-west-2',config=Config(
        connect_timeout=5,read_timeout=30,retries={'total_max_attempts':3,'mode':'standard'}))
    try:
        receipt=export_generation({'run':root},workspace/'manifests',
            S3Objects(client,args.bucket,args.prefix+'/results.chunks'),
            deadline=args.deadline,chunk_bytes=64*2**20)
        status.update(state='complete',finished=time.time(),remote_verified=True,export=receipt)
    except BaseException as error:
        status.update(state='failed',finished=time.time(),error=repr(error))
        raise
    finally:
        save(receipt_path,status)
        client.put_object(Bucket=args.bucket,Key=args.prefix+'/backup_status.json',
            Body=json.dumps(status).encode(),ServerSideEncryption='AES256')
        subprocess.run(['sync'],check=True)
        print(json.dumps(status),flush=True)


if __name__=='__main__':main()
