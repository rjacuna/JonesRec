"""Restore a checksum-verified chunked export from its recorded S3 manifest key."""
import argparse,hashlib,json
from pathlib import Path
import boto3
from botocore.config import Config
from checkpoint_export import S3Objects,restore_files


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bucket',required=True);p.add_argument('--manifest-key',required=True)
    p.add_argument('--directory',type=Path,required=True);p.add_argument('--region',default='us-west-2')
    a=p.parse_args()
    prefix,separator,name=a.manifest_key.rpartition('/manifests/')
    if not separator or not name.endswith('.json'):raise ValueError('expected content-addressed manifest key')
    expected=name[:-5]
    client=boto3.client('s3',region_name=a.region,config=Config(connect_timeout=5,read_timeout=20,retries={'total_max_attempts':2,'mode':'standard'}))
    response=client.get_object(Bucket=a.bucket,Key=a.manifest_key)
    try:raw=response['Body'].read(32*2**20+1)
    finally:response['Body'].close()
    if len(raw)>32*2**20 or hashlib.sha256(raw).hexdigest()!=expected:raise ValueError('manifest checksum/size mismatch')
    restore_files(json.loads(raw),a.directory,S3Objects(client,a.bucket,prefix).open)

if __name__=='__main__':main()
