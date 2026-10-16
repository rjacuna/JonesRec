"""Resume the recorded AMI builder within its original two-hour deadline."""
import base64,datetime,hashlib,json,time
from pathlib import Path
from awscli.botocore.session import Session
from build_ami import ROOT,HERE,OUT,ACCOUNT,REGION,write

def main():
    state=json.loads((OUT/'cloud_state.json').read_text());instance=state['instance'];deadline=state['deadline']
    assert time.time()<deadline
    session=Session(profile='jonesrec');ec2=session.create_client('ec2',region_name=REGION);ssm=session.create_client('ssm',region_name=REGION)
    try:
        script='set -euo pipefail\nshutdown -P +'+str(max(1,int((deadline-time.time())/60)-5))+'\ncd /opt/jonesrec-image\n'
        for name in ['Dockerfile','validate_environment.py','install_exact_ore.py']:
            raw=(HERE/name).read_bytes();script+=f"printf '%s' '{base64.b64encode(raw).decode()}' | base64 -d > {name}\n"
        script+="echo building > /var/lib/jonesrec-image-status\ntrap 'echo failed > /var/lib/jonesrec-image-status' ERR\ntimeout 90m docker build -t jonesrec-sage:prepared . > /var/log/jonesrec-image-build-retry.log 2>&1\ndocker run --rm --network none jonesrec-sage:prepared > /opt/jonesrec-image/runtime.json\necho complete > /var/lib/jonesrec-image-status\n"
        cmd=ssm.send_command(InstanceIds=[instance],DocumentName='AWS-RunShellScript',Parameters={'commands':['bash -c '+__import__('shlex').quote(script)],'executionTimeout':['5400']})['Command']['CommandId']
        state.update(stage='retry_build',command=cmd);write('cloud_state.json',state);last_log=0
        while time.time()<deadline:
            try:r=ssm.get_command_invocation(CommandId=cmd,InstanceId=instance)
            except ssm.exceptions.InvocationDoesNotExist:time.sleep(2);continue
            if r['Status']=='Success':break
            if r['Status'] in ['Failed','Cancelled','TimedOut']:raise RuntimeError(str(r))
            if time.time()-last_log>45:print('BUILD_RETRY',r['Status'],flush=True);last_log=time.time()
            time.sleep(10)
        else:raise TimeoutError('original two-hour deadline')
        checkcmd=ssm.send_command(InstanceIds=[instance],DocumentName='AWS-RunShellScript',Parameters={'commands':['set -e; cat /opt/jonesrec-image/runtime.json; docker image inspect jonesrec-sage:prepared --format "{{.Id}}"; cloud-init clean --logs --machine-id; rm -f /etc/ssh/ssh_host_*'],'executionTimeout':['30']})['Command']['CommandId']
        for _ in range(25):
            try:r=ssm.get_command_invocation(CommandId=checkcmd,InstanceId=instance)
            except ssm.exceptions.InvocationDoesNotExist:time.sleep(1);continue
            if r['Status'] in ['Success','Failed']:break
            time.sleep(1)
        assert r['Status']=='Success',r
        write('runtime_validation.json',r);print('RUNTIME_VALIDATED',r['StandardOutputContent'],flush=True)
        ec2.stop_instances(InstanceIds=[instance]);ec2.get_waiter('instance_stopped').wait(InstanceIds=[instance],WaiterConfig={'Delay':5,'MaxAttempts':50})
        name='jonesrec-sage-10-10-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
        tags=[{'Key':'Project','Value':'JonesRec'},{'Key':'Name','Value':name}]
        image=ec2.create_image(InstanceId=instance,Name=name,Description='SageMath 10.10 and current upstream exact ore_algebra in Docker; optional analytic Cython extensions omitted',NoReboot=False,TagSpecifications=[{'ResourceType':k,'Tags':tags} for k in ['image','snapshot']])['ImageId']
        state.update(stage='image_pending',image=image);write('cloud_state.json',state);print('AMI_CREATED',image,flush=True)
        while time.time()<deadline:
            rec=ec2.describe_images(ImageIds=[image])['Images'][0]
            if rec['State']=='available':break
            if rec['State']=='failed':raise RuntimeError(str(rec.get('StateReason')))
            time.sleep(15)
        else:raise TimeoutError('AMI still pending; builder stopped')
        assert rec['OwnerId']==ACCOUNT and not rec['Public']
        request=json.loads((OUT/'launch_request.json').read_text());request.update(ImageId=image,DryRun=True)
        try:ec2.run_instances(**request)
        except ec2.exceptions.ClientError as e:
            if e.response['Error']['Code']!='DryRunOperation':raise
        else:raise RuntimeError('expected dry run')
        write('ami.json',rec);state.update(stage='complete',custom_ami_launch_dry_run='DryRunOperation',finished=time.time());write('cloud_state.json',state)
        print('AMI_READY',image,'BUILDER_STOPPED',instance,flush=True)
    except BaseException as e:
        state.update(stage='interrupted',error=str(e));write('cloud_state.json',state);raise
    finally:
        status=ec2.describe_instances(InstanceIds=[instance])['Reservations'][0]['Instances'][0]['State']['Name']
        if status not in ['stopped','stopping','terminated','shutting-down']:ec2.stop_instances(InstanceIds=[instance])

if __name__=='__main__':main()
