"""Stop the one recorded AMI builder at its original absolute deadline."""
import argparse,json,time
from pathlib import Path
from awscli.botocore.session import Session

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--state',type=Path,default=Path(__file__).resolve().parents[2]/'out/aws_ami_build/cloud_state.json')
    p=parser.parse_args().state
    state=json.loads(p.read_text());deadline=state['deadline'];instance=state['instance']
    client=Session(profile='jonesrec').create_client('ec2',region_name=state['region'])
    while time.time()<deadline:time.sleep(min(20,deadline-time.time()))
    status=client.describe_instances(InstanceIds=[instance])['Reservations'][0]['Instances'][0]['State']['Name']
    if status not in ('stopped','stopping','terminated','shutting-down'):client.stop_instances(InstanceIds=[instance])
    p.with_name('deadline_watchdog_result.json').write_text(json.dumps({'instance':instance,'previous_state':status,'deadline_enforced':True},indent=2)+'\n')

if __name__=='__main__':main()
