# Instance and computation control

The installed JonesRecOperator policy was checked with SimulatePrincipalPolicy,
using its actual role ARN rather than only the proposed policy document.
All 11 lifecycle tests passed; see lifecycle-verification.json.

- StartInstances is allowed for Project=JonesRec instances with an approved
  type and the fixed JonesRecCompute instance profile.
- StopInstances is allowed for Project=JonesRec instances in us-west-2.
  Stopping does not require the approved type or instance profile conditions:
  changing a machine's size or profile does not remove the stop permission.
- RebootInstances is allowed for the same tagged resources.
- SendCommand is allowed with AWS-RunShellScript on Project=JonesRec machines.
  This permits starting, inspecting and stopping computations inside them.
- GetCommandInvocation permits reading the command results.
- Unrelated and untagged instances are not controllable by this role.

The Project tag is mandatory at launch and cannot be removed or reassigned
by the operator: its CreateTags permission works only during creation.
The operator has no DeleteTags permission.

Long calculations should run as named systemd services, separate from the
short-lived SSM command that starts them. A stop command should stop the
named service, terminate its complete process group, and confirm it is
inactive. Preserve the evaluator's committed checkpoints. Stopping the job
does not stop EC2; stopping EC2 is a separate action for ending compute use.
AWS documents SSM CancelCommand as best effort, so cancellation alone is not
evidence that the calculation's child processes have stopped.

No IAM permission expansion was necessary for these operations. No instance
or computation was started or stopped by this verification. EC2 and SSM
inventories were empty. A real start/status/stop cycle remains to be tested
after gptsol sign-in is active and a machine has been authorized for launch.

Reference: https://docs.aws.amazon.com/goto/WebAPI/ssm-2014-11-06/CancelCommand
