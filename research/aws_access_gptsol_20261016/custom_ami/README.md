# Custom private AMI launch permission

The current JonesRecOperations inline policy is operator-base-v4.json. It
preserves the prior pinned Ubuntu image and adds one RunInstances statement
for images in us-west-2 with all three conditions:

- ec2:Owner = 037997917226
- ec2:ResourceTag/Project = JonesRec
- ec2:Public = false

AWS service-authorization metadata confirms that all three condition keys
apply to the image resource of RunInstances. Image ARNs have an empty account
field, so the owner condition is essential.

Access Analyzer validation, seven pre-installation policy simulations, exact
live policy readback and nine installed-principal simulations passed. Tests
reject foreign owners, public images, absent/wrong project tags and another
region, and retain the pinned Ubuntu allowance. CreateImage and IAM CreateRole
remain explicitly denied. Trust, worker role, network constraints, encrypted
disk constraints, approved instance types and instance lifecycle permissions
were not changed.

An actual RunInstances DryRun through the AWS MCP connection returned
DryRunOperation under JonesRecOperator/jonesrec-local for the original Ubuntu
image. A custom-image live dry-run remains pending: no such image was created
by this change. Policy simulation is not a substitute for that future check.

Only the existing owner bootstrap session performed the inline-policy update;
the default computation identity remains JonesRecOperator. No instance or
image was created. This grants launch permission only, not AMI creation,
import, publication, sharing, or general image administration. Docker images
can also run on the existing approved Ubuntu AMI without a custom AMI.

The before-policy and exact update source are retained for audit/recovery.
update.py deliberately refuses an unexpected live starting policy; it is not
a generic policy overwrite tool. Existing activation/control_v2 receipts
remain historical evidence of the earlier versions.
