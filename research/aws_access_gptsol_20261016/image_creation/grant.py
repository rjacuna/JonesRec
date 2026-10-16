"""Authorize baking private project AMIs from tagged project instances only."""
import copy,json
from pathlib import Path
from awscli.botocore.session import Session
H=Path(__file__).resolve().parent

def save(name,value):
    p=H/name;s=json.dumps(value,sort_keys=True,indent=2)+'\n'
    if p.exists():
        if p.read_text()!=s:raise ValueError('audit conflict: '+name)
    else:p.write_text(s)

def main():
    s=Session(profile='account-root-bootstrap');iam=s.create_client('iam',region_name='us-west-2')
    account=s.create_client('sts',region_name='us-west-2').get_caller_identity()['Account']
    assert account=='037997917226'
    old=iam.get_role_policy(RoleName='JonesRecOperator',PolicyName='JonesRecOperations')['PolicyDocument']
    new=copy.deepcopy(json.loads((H.parent/'custom_ami/operator-base-v4.json').read_text()))
    new['Statement'][0]['NotAction'].append('ec2:CreateImage')
    new['Statement'] += [
      {'Sid':'BakeFromProjectInstance','Effect':'Allow','Action':'ec2:CreateImage','Resource':f'arn:aws:ec2:us-west-2:{account}:instance/*','Condition':{'StringEquals':{'ec2:ResourceTag/Project':'JonesRec','ec2:InstanceProfile':f'arn:aws:iam::{account}:instance-profile/JonesRecCompute'}}},
      {'Sid':'CreateTaggedImageAndSnapshots','Effect':'Allow','Action':'ec2:CreateImage','Resource':['arn:aws:ec2:us-west-2::image/*',f'arn:aws:ec2:us-west-2:{account}:snapshot/*'],'Condition':{'StringEquals':{'aws:RequestTag/Project':'JonesRec'}}},
      {'Sid':'TagBakedImageAndSnapshots','Effect':'Allow','Action':'ec2:CreateTags','Resource':['arn:aws:ec2:us-west-2::image/*',f'arn:aws:ec2:us-west-2:{account}:snapshot/*'],'Condition':{'StringEquals':{'ec2:CreateAction':'CreateImage','aws:RequestTag/Project':'JonesRec'}}}]
    assert old in (json.loads((H.parent/'custom_ami/operator-base-v4.json').read_text()),new),'unexpected live policy'
    save('operator-base-v5.json',new)
    findings=s.create_client('accessanalyzer',region_name='us-west-2').validate_policy(policyDocument=json.dumps(new),policyType='IDENTITY_POLICY')['findings']
    save('validation.json',findings)
    assert not any(f['findingType'] in ['ERROR','SECURITY_WARNING'] for f in findings),findings
    tests=[]
    for project,expected in [('JonesRec',True),('Other',False)]:
      arn=f'arn:aws:ec2:us-west-2:{account}:instance/i-0123456789abcdef0'
      ctx=[{'ContextKeyName':'ec2:ResourceTag/Project','ContextKeyType':'string','ContextKeyValues':[project]},{'ContextKeyName':'ec2:InstanceProfile','ContextKeyType':'string','ContextKeyValues':[f'arn:aws:iam::{account}:instance-profile/JonesRecCompute']}]
      result=iam.simulate_custom_policy(PolicyInputList=[json.dumps(new)],ActionNames=['ec2:CreateImage'],ResourceArns=[arn],ContextEntries=ctx)['EvaluationResults'][0]
      assert (result['EvalDecision']=='allowed')==expected
      tests.append(result)
    save('tests.json',tests)
    iam.put_role_policy(RoleName='JonesRecOperator',PolicyName='JonesRecOperations',PolicyDocument=json.dumps(new))
    readback=iam.get_role_policy(RoleName='JonesRecOperator',PolicyName='JonesRecOperations')['PolicyDocument'];assert readback==new
    save('readback.json',readback)
    print('Scoped CreateImage permission installed; no IAM administration or image sharing allowed.')

if __name__=='__main__':main()
