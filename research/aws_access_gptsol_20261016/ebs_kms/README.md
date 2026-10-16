# Encrypted EBS launch permission repair

The first real builder launch terminated with Client.InvalidKMSKey.InvalidState
although the fixed AWS-managed default EBS key was Enabled. The preceding EC2
launch dry-run had passed. The role lacked the KMS permissions required for
encrypted volumes.

`authorize.py` is the one-time v5 → v6 migration. It restricts use to the fixed
account EBS key through EC2 in us-west-2, with the same caller account, and
permits CreateGrant only for an AWS resource. It adds no IAM administration.
The next encrypted builder boot succeeded. The v7 policy subsequently adds the
snapshot-creation ARN placeholder described in `../image_creation/README.md`.
