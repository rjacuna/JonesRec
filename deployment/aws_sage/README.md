# SageMath container and private EC2 AMI

This runtime prepares software only. It starts no knot benchmark, matrix
construction, Hhat route, or annihilation calculation.

The selected official Linux/amd64 SageMath image is 10.10, the latest stable
tag when prepared. The image digest and current upstream ore_algebra commit
are recorded in inputs.json. SnapPy 3.3.2 and psutil are installed alongside it.

The ordinary upstream ore_algebra installation was attempted first. Its
optional analytic Cython extensions failed because the current code imports
sage.libs.arb headers absent from SageMath 10.10. install_exact_ore.py packages
the unmodified upstream Python modules without compiling those extensions.
This supplies exact Ore algebra operations; optional accelerated numerical
analytic functions are not part of this image. No mathematical library source
is patched. The runtime validator exercises Ore commutation, exact linear
algebra and SnapPy, and reports this limitation explicitly.

Build context: copy Dockerfile, validate_environment.py and install_exact_ore.py
alongside the upstream archive named ore_algebra.tar.gz. Its expected commit
and SHA-256 are in inputs.json. Then run docker build on Linux/amd64.

The cloud builder uses the approved Ubuntu AMI, encrypted 64 GiB gp3 root
storage, the JonesRecCompute instance profile, and the fixed project network.
It is a temporary r8i.4xlarge. An independent deadline watchdog and guest
shutdown timer bound the build; stop preserves partial work. Runtime receipts
are retrieved before the instance is stopped and imaged. First-boot identity
state and generated SSH host keys are cleared before capture. The AMI is
private and tagged Project=JonesRec. The custom-image launch is checked with
EC2 DryRun, which is authorization verification rather than a guest boot test.

The initial encrypted-disk launch exposed missing KMS permissions despite an
EC2 dry-run succeeding. The fixed default EBS key is now allowed only through
EC2 in this account. CreateImage also uses an account-empty snapshot ARN
placeholder before the snapshot exists; its tag-restricted creation permission
covers that placeholder. IAM update evidence is under
research/aws_access_gptsol_20261016/image_creation and ebs_kms.

Progress and recovery files live under out/aws_ami_build. build_ami.py refuses
to launch another instance when a recorded build exists. resume_build.py
rebuilds in the existing live instance; finalize_ami.py captures the validated
stopped instance and recovers an existing named image instead of duplicating
it. Retain the original absolute deadline on retries.

The AMI contains the runtime container, not the repository's data stores or
credentials. Mount a separately prepared source/data directory for later
benchmarking. Do not copy the whole developer home directory into an image.

## Local emulation and correctness checks

On the ARM Mac, Docker CLI + Colima use Apple's Virtualization framework and
Rosetta to run this Linux/amd64 container. Create the isolated VM with:

```sh
colima start --profile jonesrec --vm-type vz --vz-rosetta --cpus 4 --memory 8 --disk 60 --activate=false
```

Run `deployment/aws_sage/local_container.sh build /absolute/path/to/ore_algebra.tar.gz`
with the archive described in inputs.json. The script verifies the archive and
uses a temporary build context. It explicitly selects Docker context
`colima-jonesrec` and platform `linux/amd64`.

Run `deployment/aws_sage/local_container.sh check /absolute/path/to/new/receipts`
to perform correctness checks. The repository is mounted read-only and
networking is disabled during the checks. The receipt records source and input
hashes. It refuses to overwrite an existing receipt.

The checks cover SageMath/Ore commutation, SnapPy peripheral words, colors
2–4 for 3_1, 4_1, 5_1 and 5_2 against stored polynomials and independent Sage
results, and all 20 saved enhanced 5_2 diagrams with the default packed,
polynomial-sharing, compact-boundary engine. Repeated reads verify cached
recovery. SnapPy's chosen chirality is recorded explicitly when it differs
from the stored diagram. These are compatibility checks, not timing
benchmarks, full U/V construction, or annihilation certification.
