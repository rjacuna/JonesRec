"""Apply the authorized private project-AMI launch extension; launch nothing."""
import copy
import hashlib
import json
from pathlib import Path
from awscli.botocore.session import Session

HERE=Path(__file__).resolve().parent
ACCOUNT='037997917226'
ROLE='JonesRecOperator'
REGION='us-west-2'

def save(name,value):
    path=HERE/name
    data=json.dumps(value,indent=2,sort_keys=True,default=str)+'\n'
    if path.exists():
        if path.read_text()!=data:raise ValueError('immutable audit conflict: '+name)
    else:
        with path.open('x') as stream:stream.write(data)

def contexts(owner=ACCOUNT,project='JonesRec',public='false'):
    values={'ec2:Owner':owner,'ec2:Public':public}
    if project is not None:values['ec2:ResourceTag/Project']=project
    return [{'ContextKeyName':k,'ContextKeyValues':[v],
             'ContextKeyType':'boolean' if k=='ec2:Public' else 'string'} for k,v in values.items()]

def main():
    session=Session(profile='account-root-bootstrap')
    iam=session.create_client('iam',region_name=REGION)
    analyzer=session.create_client('accessanalyzer',region_name=REGION)
    identity=session.create_client('sts',region_name=REGION).get_caller_identity()
    if identity['Account']!=ACCOUNT:raise ValueError('wrong account')
    role_before=iam.get_role(RoleName=ROLE)['Role']
    before=iam.get_role_policy(RoleName=ROLE,PolicyName='JonesRecOperations')['PolicyDocument']
    expected=json.loads((HERE.parent/'activation/operator-base-v3.json').read_text())
    if before!=expected:raise ValueError('live policy differs from reviewed v3; refusing overwrite')
    after=copy.deepcopy(before)
    after['Statement'].insert(3,{
        'Sid':'LaunchPrivateOwnedProjectImages','Effect':'Allow','Action':'ec2:RunInstances',
        'Resource':f'arn:aws:ec2:{REGION}::image/*',
        'Condition':{'StringEquals':{'ec2:Owner':ACCOUNT,'ec2:ResourceTag/Project':'JonesRec'},
                     'Bool':{'ec2:Public':'false'}}})
    save('operator-base-before.json',before)
    save('operator-base-v4.json',after)
    checks=analyzer.validate_policy(policyDocument=json.dumps(after),policyType='IDENTITY_POLICY')['findings']
    save('validation.json',checks)
    if any(x['findingType'] in ('ERROR','SECURITY_WARNING') for x in checks):raise ValueError('policy validation failed')
    tests=[('private_owned_tagged',f'arn:aws:ec2:{REGION}::image/ami-0123456789abcdef0',contexts(),True),
           ('other_owner',f'arn:aws:ec2:{REGION}::image/ami-0123456789abcdef0',contexts(owner='111122223333'),False),
           ('public_image',f'arn:aws:ec2:{REGION}::image/ami-0123456789abcdef0',contexts(public='true'),False),
           ('untagged_image',f'arn:aws:ec2:{REGION}::image/ami-0123456789abcdef0',contexts(project=None),False),
           ('wrong_tag',f'arn:aws:ec2:{REGION}::image/ami-0123456789abcdef0',contexts(project='Other'),False),
           ('wrong_region','arn:aws:ec2:us-east-1::image/ami-0123456789abcdef0',contexts(),False),
           ('original_pinned_ubuntu',f'arn:aws:ec2:{REGION}::image/ami-03d70b8354a16a8bc',[],True)]
    proposed=[]
    for label,arn,ctx,allowed in tests:
        r=iam.simulate_custom_policy(PolicyInputList=[json.dumps(after)],ActionNames=['ec2:RunInstances'],ResourceArns=[arn],ContextEntries=ctx)['EvaluationResults'][0]
        if (r['EvalDecision']=='allowed')!=allowed:raise ValueError('simulation mismatch '+label)
        proposed.append({'test':label,'expected_allowed':allowed,'evaluation':r})
    save('proposed_tests.json',proposed)
    # The only AWS mutation in this script.
    iam.put_role_policy(RoleName=ROLE,PolicyName='JonesRecOperations',PolicyDocument=json.dumps(after))
    actual=iam.get_role_policy(RoleName=ROLE,PolicyName='JonesRecOperations')['PolicyDocument']
    if actual!=after:raise ValueError('readback differs')
    role_after=iam.get_role(RoleName=ROLE)['Role']
    if role_before['AssumeRolePolicyDocument']!=role_after['AssumeRolePolicyDocument']:raise ValueError('trust changed unexpectedly')
    save('readback.json',actual)
    installed=[]
    for label,arn,ctx,allowed in tests:
        r=iam.simulate_principal_policy(PolicySourceArn=role_after['Arn'],ActionNames=['ec2:RunInstances'],ResourceArns=[arn],ContextEntries=ctx)['EvaluationResults'][0]
        if (r['EvalDecision']=='allowed')!=allowed:raise ValueError('installed simulation mismatch '+label)
        installed.append({'test':label,'expected_allowed':allowed,'evaluation':r})
    for action,arn in [('iam:CreateRole',f'arn:aws:iam::{ACCOUNT}:role/Unrequested'),('ec2:CreateImage',f'arn:aws:ec2:{REGION}:{ACCOUNT}:instance/i-0123456789abcdef0')]:
        r=iam.simulate_principal_policy(PolicySourceArn=role_after['Arn'],ActionNames=[action],ResourceArns=[arn])['EvaluationResults'][0]
        if r['EvalDecision']!='explicitDeny':raise ValueError('unexpected administrative privilege')
        installed.append({'test':action+'_remains_denied','expected_allowed':False,'evaluation':r})
    save('installed_tests.json',installed)
    save('result.json',{'account':ACCOUNT,'role':ROLE,'policy':'JonesRecOperations','trust_unchanged':True,
         'only_change':'Add private account-owned Project=JonesRec AMI launch permission in us-west-2',
         'policy_sha256':hashlib.sha256(json.dumps(after,sort_keys=True).encode()).hexdigest(),
         'validation_findings':len(checks),'installed_tests_passed':len(installed),
         'instances_launched':0,'images_created':0,'new_iam_administration_permissions':False,
         'custom_image_live_dry_run':'pending creation of an actual private tagged AMI'})
    print('Updated and read back role; all',len(installed),'installed policy tests passed. No image or instance created.')

if __name__=='__main__':
    main()
