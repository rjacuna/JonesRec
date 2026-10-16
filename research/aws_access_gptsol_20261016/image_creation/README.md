# Private AMI creation permissions

The initial scoped role could launch the approved base image and project-tagged
private AMIs but could not create an AMI. `grant.py` is the one-time v4 → v5
migration: it permits CreateImage only from a Project=JonesRec instance with
the JonesRecCompute instance profile, and requires Project=JonesRec tags on
new images and snapshots. It does not permit image publication or IAM changes.

An actual CreateImage call showed EC2 authorizes snapshot creation against
`arn:aws:ec2:us-west-2::snapshot/*` before an account-owned snapshot exists.
The final v7 policy adds that resource only to the two tag-constrained image
creation statements. `operator-base-v7.json` records the applied final policy,
including the v6 KMS change documented in `../ebs_kms/README.md`.

The historical migration scripts deliberately reject an unexpected live policy;
do not replay them to downgrade the current v7 policy. The resulting AMI and
successful real EC2 launch dry-run are recorded in
`deployment/aws_sage/ami_receipt.json`. A launch dry-run does not test booting.
