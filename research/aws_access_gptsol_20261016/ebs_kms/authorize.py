"""Repair encrypted EBS launch access to the account's fixed default key."""
import copy,json
from pathlib import Path
from awscli.botocore.session import Session
H=Path(__file__).resolve().parent
KEY='arn:aws:kms:us-west-2:037997917226:key/23c14a77-6b3e-4718-a0ac-5bd048e9b0b7'

def save(n,v):
    p=H/n;s=json.dumps(v,indent=2,sort_keys=True)+'\n'
    if p.exists():assert p.read_text()==s
    else:p.write_text(s)

def main():
    s=Session(profile='account-root-bootstrap');iam=s.create_client('iam',region_name='us-west-2')
    old=iam.get_role_policy(RoleName='JonesRecOperator',PolicyName='JonesRecOperations')['PolicyDocument']
    assert old==json.loads((H.parent/'image_creation/operator-base-v5.json').read_text())
    new=copy.deepcopy(old);ops=['kms:Decrypt','kms:DescribeKey','kms:GenerateDataKeyWithoutPlaintext','kms:ReEncryptFrom','kms:ReEncryptTo','kms:CreateGrant']
    new['Statement'][0]['NotAction']+=ops
    conditions={'StringEquals':{'kms:ViaService':'ec2.us-west-2.amazonaws.com','kms:CallerAccount':'037997917226'}}
    new['Statement'] += [{'Sid':'UseFixedEbsKeyThroughEC2','Effect':'Allow','Action':ops[:-1],'Resource':KEY,'Condition':conditions},
       {'Sid':'GrantFixedEbsKeyToAWSResource','Effect':'Allow','Action':'kms:CreateGrant','Resource':KEY,'Condition':{**conditions,'Bool':{'kms:GrantIsForAWSResource':'true'}}}]
    findings=s.create_client('accessanalyzer',region_name='us-west-2').validate_policy(policyDocument=json.dumps(new),policyType='IDENTITY_POLICY')['findings'];save('validation.json',findings)
    assert not any(f['findingType'] in ('ERROR','SECURITY_WARNING') for f in findings)
    save('operator-base-v6.json',new)
    iam.put_role_policy(RoleName='JonesRecOperator',PolicyName='JonesRecOperations',PolicyDocument=json.dumps(new))
    actual=iam.get_role_policy(RoleName='JonesRecOperator',PolicyName='JonesRecOperations')['PolicyDocument'];assert actual==new;save('readback.json',actual)
    print('Fixed-key, EC2-only KMS permissions installed.')

if __name__=='__main__':main()
