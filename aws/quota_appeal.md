Subject: Request to raise "Running On-Demand P instances" and "All P Spot Instance Requests" to 16 vCPUs in us-west-2 (cases 178954496800371 and 178954512500526)

Hello,

Thank you for the partial approval of these two quotas at 8 vCPUs. Unfortunately 8 vCPUs cannot launch any P-family instance: the smallest P instance offered in us-west-2 (and in the other regions I checked: us-east-1, us-east-2, eu-west-1) is p5.4xlarge, which has 16 vCPUs; p3.2xlarge and p2.xlarge, the historical 8-vCPU P types, are no longer offered. I am asking for both quotas to be raised from 8 to 16 vCPUs, i.e. exactly one p5.4xlarge (1 x H100 80 GB), in us-west-2.

What I need
- Instance: p5.4xlarge, one instance at a time, spot preferred (on-demand as fallback), us-west-2.
- Usage: a few batch runs of 1 to 3 hours each over the coming weeks, launched by a script that terminates the instance when the job finishes and uploads results to S3. No persistent fleet, no scaling.
- Estimated spend: under USD 50 in total at current spot prices.

Why an H100 specifically, and not a G-family GPU
The workload is exact integer computation in a finite field, not machine learning. It evaluates coloured Jones polynomials of knots (research on the quantum A-polynomial / AJ conjecture) by batched products of matrices of size about 150 x 150 over GF(p) with 31-bit primes. The exact product is carried out as three fp64 matrix products on 16-bit limbs, so the throughput that matters is double-precision matrix throughput. The H100 offers full-rate fp64 tensor cores (about 50 TFLOPS), while the G-family GPUs available in 8-vCPU sizes (A10G, L4, L40S, T4) run fp64 at 1/32 to 1/64 of their fp32 rate, which makes them no faster than the CPU for this arithmetic. The remaining part of the job (building the recoupling tables) needs the 16 vCPUs of p5.4xlarge as well; an 8-vCPU machine would be CPU-bound. The job has been benchmarked on my own hardware and on the CPU path; the H100 reduces a run that takes about a day locally to about two hours.

Account context
- Account 037997917226, region us-west-2; an IAM role for EC2 (jonesrec-ec2) with S3 access to one bucket, a dedicated security group, a key pair and a launch script are already in place. Billing is by card, no outstanding issues.
- The instance will run the AWS Deep Learning AMI (Ubuntu) with CuPy; nothing is exposed publicly.

I would be grateful if the existing cases could be updated to 16 vCPUs for both quotas rather than opening new requests.

Best regards,
[name]
