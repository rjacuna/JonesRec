# Scoped login activated

The gptsol browser login succeeded. Both the jonesrec profile and the default
AWS CLI profile now assume JonesRecOperator as jonesrec-local. The previous
default root login is retained only in the account-root-bootstrap profile
for explicit account-owner setup. No credentials are stored in this folder.

Live checks under the assumed role passed:

- STS returned the expected assumed-role identity.
- EC2 inventory and Systems Manager inventory were readable, with no nodes.
- The project S3 bucket was readable.
- IAM ListUsers returned AccessDenied, as intended.
- A complete r8i.8xlarge RunInstances request with the fixed instance profile,
  required tags, IMDSv2, encrypted gp3 root volume and recorded network passed
  AWS's DryRun authorization check. No instance or object was created.

The real dry-run found a gap missed by the earlier policy simulations.
For this public Canonical image, EC2's actual authorization context supplied
ec2:Owner=amazon, while DescribeImages reported OwnerId=099720109477.
Consequently the old owner-ID condition denied launch. The corrected
operator-base-v3.json pins the independently verified image ARN explicitly,
without broadening permission to other public images. It was validated by
Access Analyzer and read back from IAM before repeating the successful test.
Changing the pinned Ubuntu image later needs an account-owner policy update.

verification.json records the successful live checks. verify.py repeats the
read-only checks and launch dry-run using the installed local SDK and the
jonesrec profile. Invoke it with the AWS CLI's Python runtime:

```
/opt/homebrew/Cellar/awscli/2.36.46/libexec/bin/python research/aws_access_gptsol_20261016/activation/verify.py
```

The official AWS MCP connector returned an expired-session error twice.
That connector needs reinitialization separately; the verified local SDK
uses the scoped role and works. The SDK fallback does not print credentials.
There is still no live instance start/stop or in-instance job-control test;
those require an authorized instance launch.

Earlier setup receipts intentionally retain their historical pending-login
status and original policy. This directory records the activated state and
the corrected installed base policy; control_v2's supplementary policy and
worker permissions remain installed unchanged.
