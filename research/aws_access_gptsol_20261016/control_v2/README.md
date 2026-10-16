# Computation control, revision 2

The installed role now combines the original JonesRecOperations inline
policy (updated as operator-base-v2.json) and the customer-managed
JonesRecComputeControl policy (operator-control-v2.json). The earlier
policies and test receipts in the parent directory describe revision 1.

## Capabilities

- Launch, start, stop, reboot and terminate tagged JonesRec EC2 machines.
- Resize a stopped machine between the approved x86 instance sizes.
- Grow and attach project disks; create, inspect, restore and delete project
  snapshots. Disk creation and resizing retain the per-volume 4-TiB,
  16000-IOPS and 1000-MiB/s limits and encrypted gp3 requirement.
- Run arbitrary shell commands on tagged machines through AWS-RunShellScript.
  This supports package installation, builds, edits, computation, process
  control, resource monitoring and log inspection with the SSM host user's
  privileges. On the planned Ubuntu hosts, ensure SSM's administrative
  user/sudo setup is functioning during the first real smoke test.
- Open interactive shell sessions using the fixed JonesRecShell document,
  with 20-minute idle and 60-minute maximum session limits. Persistent jobs
  must run as named services independently of the interactive session.
- Read session and command status, terminate/resume own sessions and request
  command cancellation. SSM CancelCommand is a regional, resource-unscoped
  permission; cancellation is only best effort. Actual job stop must stop
  and verify the named service/process group.
- Create buckets named jonesrec-037997917226-* in us-west-2; list and delete
  owned buckets in that namespace; manage encryption, tags and versioning.
- Read/write/delete project objects, including old versions, and manage
  multipart transfers. No bucket or object was deleted during setup.
- The fixed EC2 worker role can transfer data to/from owned project buckets;
  bucket creation/deletion remains an operator capability.

New S3 buckets have public-access blocking and bucket-owner-enforced
ownership by AWS default. The role cannot put bucket policies, change ACLs
or disable public-access blocking. Public exposure is not needed to manage
the computation. The fixed session document is Active and read back exactly.

## Remaining limits

The operator still cannot create credentials, users or roles, alter IAM
policies, assume another role, or pass any role except JonesRecCompute to
EC2. It cannot alter network security rules or manage unrelated resources.
The approved machine-size list and AWS quotas still apply; a new machine
family/size or quota increase requires account-owner setup. The fixed AMI
owner is Canonical and the network is the recorded default VPC/subnets.
Hardware capacity, instance RAM, disk space and service availability remain
real constraints. These are not guarantees of runtime success.

The immediate activation blocker remains gptsol console-password/MFA setup
and first browser login. No long-lived access key was created. Temporary
login renewal can require the owner again. The default session is still root
until activation and verification of the scoped profile.

## Evidence and next live test

Access Analyzer reported no findings for all three updated policy documents.
All 37 installed-principal simulations passed, covering prior lifecycle
permissions plus bucket creation/deletion, object-version access, interactive
shells, resize, snapshots and negative authorization checks. Installed
policies, attachment and the active SSM document match the saved design.

No actual instance, job, bucket or object was created/deleted for testing.
Once gptsol is active and a machine is authorized, verify a real instance
start/status/stop cycle, SSM shell and sudo, a dummy service start/stop with
child-process checks, checkpoint recovery, and project-bucket lifecycle
before beginning a long computation. Policy simulation does not validate
OS setup, networking or actual service behavior.

References:

- https://docs.aws.amazon.com/systems-manager/latest/userguide/getting-started-restrict-access-quickstart.html
- https://docs.aws.amazon.com/systems-manager/latest/userguide/session-manager-schema.html
- https://docs.aws.amazon.com/goto/WebAPI/ssm-2014-11-06/CancelCommand
- https://aws.amazon.com/blogs/storage/understanding-s3-block-public-access/
