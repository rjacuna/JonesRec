#!/bin/bash
# Run this with YOUR admin credentials (not the agent's).  It replaces the agent user's inline policy with
# aws/agent-policy.json and creates the one-off service-linked role that EC2 Spot needs.
#
# What changes, and why each one is needed:
#   StopOnlyOurBoxes       the tag condition was an exact match on "jonesrec-8_5", but the instances are named
#                          "jonesrec-8_5-full" and the like, so terminate was always denied and a running job could
#                          not be stopped.  Now a "jonesrec-*" prefix, which still cannot touch anything else.
#   SpotServiceLinkedRole  spot launches fail outright without this account-level role; the grant is locked to
#                          spot.amazonaws.com and can create nothing else.
#   LaunchInstance         RunInstances may only create an instance that is tagged jonesrec-* at launch (otherwise
#                          the terminate rule below could never reach it) and only of the listed compute types,
#                          which bounds the hourly rate.  The other resources a launch touches (volume, network
#                          interface, security group, subnet, key pair, image) carry no tag condition, and
#                          CreateTags is allowed only as part of RunInstances.
#   ReadPublicAmiParameters  look up current AMI ids rather than hardcoding one that goes stale.
#   s3 *ObjectTagging      server-side copies within the job bucket need it.
#   ce:GetCostAndUsage     read actual spend, so a budget cap can be checked against reality rather than arithmetic.
#
# Deliberately NOT included: creating IAM users, roles or policies; changing security groups or any other network
# rule; and anything outside the one S3 bucket and instances tagged jonesrec-*.
set -e
cd "$(dirname "$0")/.."
aws iam put-user-policy --user-name jonesrec-agent \
    --policy-name jonesrec-agent-policy --policy-document file://aws/agent-policy.json
echo "policy updated"
aws iam create-service-linked-role --aws-service-name spot.amazonaws.com 2>/dev/null \
  && echo "spot service-linked role created" \
  || echo "spot service-linked role already present"
