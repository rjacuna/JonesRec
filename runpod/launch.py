#!/usr/bin/env python3
"""RunPod launcher for the A-hat primes on A100 community pods.

    export RUNPOD_API_KEY=...  AWS_ACCESS_KEY_ID=... AWS_SECRET_ACCESS_KEY=...   (a scoped IAM user for the bucket)
    python3 launch.py pilot  --bucket s3://mybucket/jonesrec [--windows 52] [--dry-run]
    python3 launch.py batch  --bucket s3://mybucket/jonesrec --pilot 8_5_pm_p0.json --primes 1-12 --pods 2 --par 6 --windows 39
    python3 launch.py status
    python3 launch.py collect --bucket s3://mybucket/jonesrec --dest ../out/8_5_primes      (then aj/crt_pm.py with Sage)
    python3 launch.py terminate --all | --pod ID

The package (jonesrec_8_5_pmbasis.tar.gz) must be at <bucket>/jonesrec_8_5_pmbasis.tar.gz (upload once with aws s3 cp);
results land in <bucket>/results/8_5/.  Pods get the AWS keys as environment variables and remove themselves when done.
"""
import os, sys, json, subprocess, argparse, time
POD_SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'pod_run.sh')
IMAGE = 'runpod/pytorch:2.4.0-py3.11-cuda12.4.1-devel-ubuntu22.04'      # python + CUDA 12.4; cupy installed at boot
GPU = 'NVIDIA A100 80GB PCIe'
def parse_primes(s):
    out = []
    for part in s.split(','):
        if '-' in part: a, b = part.split('-'); out += list(range(int(a), int(b) + 1))
        else: out.append(int(part))
    return out
def pod_env(a, primes, pilot_uri=None, par=1, windows=52):
    env = {'PACKAGE_URI': a.bucket.rstrip('/') + '/jonesrec_8_5_pmbasis.tar.gz', 'RESULTS_URI': a.bucket.rstrip('/') + '/results/8_5/',
           'PRIMES': ' '.join(str(p) for p in primes), 'KNOT_JSON': '8_5_cjones.json', 'ORDER': '10',
           'ARGS': '--dmax=84 --cells=8_5_cells10_m42.json --windows=%d' % windows, 'PAR': str(par), 'PM_BACKEND': 'cupy',
           'STOP_WHEN_DONE': '1', 'TAG': '8_5_pm'}
    if pilot_uri: env['PILOT_URI'] = pilot_uri
    for k in ('AWS_ACCESS_KEY_ID', 'AWS_SECRET_ACCESS_KEY', 'AWS_DEFAULT_REGION', 'RUNPOD_API_KEY'):
        if os.environ.get(k): env[k] = os.environ[k]
    return env
def create(a, name, env):
    script = open(POD_SCRIPT).read()
    docker_args = "bash -c 'cat > /tmp/pod_run.sh <<\"POD_EOF\"\n%s\nPOD_EOF\nbash /tmp/pod_run.sh; sleep infinity'" % script
    if a.dry_run:
        print("DRY RUN create_pod(name=%r, image=%r, gpu=%r, cloud=COMMUNITY, min_vcpu=%d, min_mem=%d GB, env=%s)" % (
            name, IMAGE, GPU, a.vcpu, a.mem, {k: (v if 'KEY' not in k and 'SECRET' not in k else '***') for k, v in env.items()}))
        return None
    import runpod
    runpod.api_key = os.environ['RUNPOD_API_KEY']
    pod = runpod.create_pod(name=name, image_name=IMAGE, gpu_type_id=GPU, cloud_type='COMMUNITY', gpu_count=1,
                            container_disk_in_gb=40, volume_in_gb=0, min_vcpu_count=a.vcpu, min_memory_in_gb=a.mem,
                            docker_args=docker_args, env=env, allowed_cuda_versions=['12.4', '12.5', '12.6', '12.8'])
    print("created pod", pod.get('id'), name); return pod
def main():
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest='cmd', required=True)
    for c in ('pilot', 'batch'):
        s = sub.add_parser(c); s.add_argument('--bucket', required=True); s.add_argument('--windows', type=int, default=52 if c == 'pilot' else 39)
        s.add_argument('--vcpu', type=int, default=8); s.add_argument('--mem', type=int, default=60); s.add_argument('--dry-run', action='store_true')
        if c == 'batch':
            s.add_argument('--pilot', required=True, help='pilot result file name in <bucket>/results/8_5/ (e.g. 8_5_pm_p0.json)')
            s.add_argument('--primes', default='1-12'); s.add_argument('--pods', type=int, default=2); s.add_argument('--par', type=int, default=6)
    sub.add_parser('status')
    s = sub.add_parser('collect'); s.add_argument('--bucket', required=True); s.add_argument('--dest', default='.')
    s = sub.add_parser('terminate'); s.add_argument('--all', action='store_true'); s.add_argument('--pod')
    a = ap.parse_args()
    if a.cmd == 'pilot':
        create(a, 'ahat-8_5-pilot', pod_env(a, [0], None, 1, a.windows))
    elif a.cmd == 'batch':
        primes = parse_primes(a.primes); per = (len(primes) + a.pods - 1) // a.pods
        pilot_uri = a.bucket.rstrip('/') + '/results/8_5/' + a.pilot
        for j in range(a.pods):
            chunk = primes[j * per:(j + 1) * per]
            if chunk: create(a, 'ahat-8_5-batch%d' % j, pod_env(a, chunk, pilot_uri, min(a.par, len(chunk)), a.windows))
    elif a.cmd == 'status':
        import runpod; runpod.api_key = os.environ['RUNPOD_API_KEY']
        for p in runpod.get_pods():
            print(p.get('id'), p.get('name'), p.get('desiredStatus'), p.get('machine', {}).get('gpuDisplayName'), 'cost/h', p.get('costPerHr'))
    elif a.cmd == 'collect':
        os.makedirs(a.dest, exist_ok=True)
        subprocess.run(['aws', 's3', 'sync', a.bucket.rstrip('/') + '/results/8_5/', a.dest], check=True)
        done = sorted(f for f in os.listdir(a.dest) if f.endswith('.json'))
        print("results:", done); print("next: sage -python ../aj/crt_pm.py 8_5_recA.json " + ' '.join(os.path.join(a.dest, f) for f in done))
    elif a.cmd == 'terminate':
        import runpod; runpod.api_key = os.environ['RUNPOD_API_KEY']
        for p in runpod.get_pods():
            if a.all or p.get('id') == a.pod:
                runpod.terminate_pod(p['id']); print("terminated", p['id'], p.get('name'))
if __name__ == '__main__':
    main()
