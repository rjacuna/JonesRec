"""Render the expanded fixed computation permissions without contacting AWS."""
from pathlib import Path
import json
P=Path(__file__).resolve().parent; A='037997917226';R='us-west-2';E=f'arn:aws:ec2:{R}:{A}:'
base=json.loads((P.parent/'operator-policy.json').read_text());worker=json.loads((P.parent/'worker-data-policy.json').read_text())
types=next(s for s in base['Statement'] if s['Sid']=='LaunchTaggedCompute')['Condition']['StringEquals']['ec2:InstanceType']
B=f'arn:aws:s3:::jonesrec-{A}-*';S=f'arn:aws:ssm:{R}:{A}:';doc=S+'document/JonesRecShell'
def st(sid,actions,res,condition=None):
 d={'Sid':sid,'Effect':'Allow','Action':actions,'Resource':res}
 if condition:d['Condition']=condition
 return d
regional={'StringEquals':{'aws:RequestedRegion':R}}
owned={'StringEquals':{'s3:ResourceAccount':A}}
tagged={'StringEquals':{'ec2:ResourceTag/Project':'JonesRec'}}
extra=[
 st('ListBuckets','s3:ListAllMyBuckets','*'),
 st('CreateProjectBuckets','s3:CreateBucket',B,{'StringEquals':{'s3:LocationConstraint':R}}),
 st('ManageProjectBuckets',['s3:DeleteBucket','s3:ListBucket','s3:ListBucketVersions','s3:ListBucketMultipartUploads','s3:GetBucketLocation','s3:GetBucketPublicAccessBlock','s3:GetBucketOwnershipControls','s3:GetBucketVersioning','s3:PutBucketVersioning','s3:GetBucketTagging','s3:PutBucketTagging','s3:GetEncryptionConfiguration','s3:PutEncryptionConfiguration'],B,owned),
 st('ManageProjectObjects',['s3:GetObject','s3:GetObjectVersion','s3:PutObject','s3:DeleteObject','s3:DeleteObjectVersion','s3:AbortMultipartUpload','s3:ListMultipartUploadParts'],B+'/*',owned),
 st('InteractiveProjectShell','ssm:StartSession',E+'instance/*',{'StringEquals':{'ssm:resourceTag/Project':'JonesRec'},'Bool':{'ssm:SessionDocumentAccessCheck':'true'}}),
 st('FixedShellDocument','ssm:StartSession',doc),
 st('ReadFixedDocuments',['ssm:GetDocument','ssm:DescribeDocument'],[doc,f'arn:aws:ssm:{R}::document/AWS-RunShellScript']),
 st('ControlOwnSessions',['ssm:ResumeSession','ssm:TerminateSession','ssmmessages:OpenDataChannel'],S+'session/${aws:userid}-*'),
 st('InspectAndCancelCommands',['ssm:DescribeSessions','ssm:GetConnectionStatus','ssm:CancelCommand'],'*',regional),
 st('ResizeProjectInstances','ec2:ModifyInstanceAttribute',E+'instance/*',{'StringEquals':{'ec2:ResourceTag/Project':'JonesRec','ec2:Attribute':'instanceType','ec2:Attribute/instanceType':types}}),
 st('ReadBootDiagnostics','ec2:GetConsoleOutput',E+'instance/*',tagged),
 st('SnapshotProjectVolumes','ec2:CreateSnapshot',E+'volume/*',tagged),
 st('CreateTaggedSnapshot','ec2:CreateSnapshot',E+'snapshot/*',{'StringEquals':{'aws:RequestTag/Project':'JonesRec'}}),
 st('DeleteProjectSnapshots','ec2:DeleteSnapshot',E+'snapshot/*',tagged),
 st('ReadStorageStatus',['ec2:DescribeSnapshots','ec2:DescribeVolumesModifications'],'*',regional),
 st('TagNewSnapshots','ec2:CreateTags',E+'snapshot/*',{'StringEquals':{'ec2:CreateAction':'CreateSnapshot','aws:RequestTag/Project':'JonesRec'}}),
 st('RestoreProjectSnapshots','ec2:CreateVolume',E+'snapshot/*',tagged),
]
actions=set(base['Statement'][0]['NotAction'])
for s in extra:actions.update([s['Action']] if isinstance(s['Action'],str) else s['Action'])
base['Statement'][0]['NotAction']=sorted(actions)
# The fixed worker can transfer files to/from any owned JonesRec bucket;
# only the local operator gets bucket creation/deletion permissions.
worker['Statement'][0]['Resource']=B;worker['Statement'][0]['Condition']=owned
worker['Statement'][1]['Resource']=B+'/*';worker['Statement'][1]['Condition']=owned
session={'schemaVersion':'1.0','description':'Fixed JonesRec interactive shell; sudo available through the SSM user','sessionType':'Standard_Stream','inputs':{'runAsEnabled':False,'idleSessionTimeout':'20','maxSessionDuration':'60'}}
for name,value in [('operator-base-v2.json',base),('operator-control-v2.json',{'Version':'2012-10-17','Statement':extra}),('worker-data-v2.json',worker),('session-document.json',session)]:
 p=P/name;raw=json.dumps(value,indent=2)+'\n'
 if p.exists() and p.read_text()!=raw:raise ValueError('immutable local design differs: '+name)
 if not p.exists():p.write_text(raw)
 print(name,len(json.dumps(value,separators=(',',':'))))
