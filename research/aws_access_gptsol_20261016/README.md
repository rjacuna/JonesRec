# Scoped JonesRec access using gptsol

Account: 037997917226. Compute region: us-west-2.

The IAM user gptsol is a human-controlled login for obtaining temporary
credentials, not an unattended user with a permanent API key. Its inline
policy permits assuming only JonesRecOperator with MFA and a jonesrec-*
session name, viewing its own identity, changing its own console password,
and enabling its own virtual MFA device. The AWS-managed
SignInLocalDevelopmentAccess policy enables the browser-based aws login flow.
It cannot create access keys, users, roles, or change other identities.

JonesRecOperator has one inline policy, operator-policy.json:

- RegionalInventory reads EC2 inventory in Oregon.
- Launch statements allow Canonical Ubuntu images, the four recorded default
  VPC subnets, existing group sg-026cec028505e1249, and tagged interfaces.
- LaunchTaggedCompute requires Project=JonesRec, a fixed JonesRecCompute
  instance profile, IMDSv2, default tenancy, and one of the listed R7i, R8i,
  or X2iedn 4xlarge/8xlarge sizes. X-family quota is still zero.
- Disk creation requires tagged, encrypted gp3 volumes, with at most 4096 GiB,
  16000 IOPS, and 1000 MiB/s per volume. Resizing has the same numerical caps.
- Lifecycle, disk attachment and deletion require the Project tag.
- PassRole permits only JonesRecCompute, only to EC2.
- SSM command execution permits only AWS-RunShellScript on tagged instances;
  regional inventory and command-result reads use APIs without per-instance
  resource scoping.
- S3 list/read/write and multipart operations apply only to the existing
  JonesRec bucket. Object deletion and bucket administration are excluded.
- An explicit deny excludes all operations outside the enumerated list,
  including IAM administration and role chaining.

The operator policy does not enforce an aggregate spending ceiling. Creating
or starting a machine is a separate task; none were launched here.

JonesRecCompute trusts EC2 and has the AWS-managed
AmazonSSMManagedInstanceCore policy plus worker-data-policy.json for the
existing JonesRec bucket. Its inline policy explicitly denies IAM changes and
role chaining. The existing instance profile has the same name.
EC2's instance-profile trust does not supply the SourceArn/SourceAccount
confused-deputy context used by some other AWS service integrations; attaching
this role is instead constrained by the operator's exact PassRole resource.

No passwords or access keys were generated. IAM confirmed zero gptsol access
keys and no console login or MFA at the final check. Role sessions are limited
to one hour. Local profiles in ~/.aws/config are prepared:

- gptsol uses a browser login_session for the gptsol IAM user.
- jonesrec assumes JonesRecOperator from gptsol as jonesrec-local.

Activation is pending the owner setting gptsol's console password and MFA,
then completing browser sign-in. Root cannot assume an IAM role. The existing
default CLI profile remains the prior root login until the scoped profile
has been activated and verified; this setup is not yet a completed switch
away from root. The source login must be treated as a human credential.

The interrupted initial setup added AssumeJonesRec and
SignInLocalDevelopmentAccess to drakezhard. Both were removed, verified by
readback. The final role trust names only gptsol with MFA. Historical setup
receipts remain in ../aws_access_20261016; its bootstrap entry points have
been retired so they cannot re-grant access to drakezhard accidentally.

AWS Access Analyzer returned no findings for the final operator, user, and
trust documents. All 23 positive/negative custom-policy simulations passed,
including denied IAM escalation, wrong-region inventory, other buckets,
other instance tags, other role passing, unapproved sizes, and IMDSv1.
The readback verifies the installed operator policy, human policy and trust
match the saved documents. Simulations are not a live launch or an assumed
role session: real sign-in, EC2 dry-run and S3 access still need verification
after activation.

The first gptsol trust update briefly encountered IAM principal propagation;
the subsequent update succeeded. API receipts preserve both attempts.

References:

- https://docs.aws.amazon.com/IAM/latest/UserGuide/id_roles_use_switch-role-cli.html
- https://docs.aws.amazon.com/cli/latest/userguide/cli-configure-role.html
- https://docs.aws.amazon.com/aws-managed-policy/latest/reference/SignInLocalDevelopmentAccess.html
- https://docs.aws.amazon.com/IAM/latest/UserGuide/best-practices.html
