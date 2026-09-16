# Â_{8_5} reconstruction by PM-Basis — package for a faster machine

Contents: `pmbasis.py` (pure numpy ≥ 1.20, Python ≥ 3.8; no Sage), `8_5_cjones.json` (J_{8_5}(N)/[N] for N = 1..70,
integer Laurent polynomials in q, Sage's normalisation J_unknot = 1), `8_5_cells10_m42.json` (allowed (b, j) cells:
Newton polygon of (L−1)·A_{8_5} with a content margin of 42 in j; `_m30` is the smaller margin),
`crt_pm.py` (Sage; combines several primes into an integer operator).

## One prime (the structural result: order, qN-degree, q-degree, term count of Â_{8_5})

    PM_THREADS=16 PM_MEM=2.5e8 python3 pmbasis.py 8_5_cjones.json 10 --dmax=84 --cells=8_5_cells10_m42.json \
        --windows=52 --prime=0 --out=8_5_pm_m42_p0.json > 8_5_pm_m42_p0.log 2>&1

* `PM_THREADS`: threads for the NTT and the batched matmuls (numpy releases the GIL; use the core count).
* `PM_MEM`: int64 entries per big transform buffer (2.5e8 ≈ 2 GB). Peak resident memory on the 619-cell run is
  roughly 5 × PM_MEM × 8 bytes plus the P matrices (a few GB); 32 GB is comfortable at 2.5e8, 16 GB use 1.2e8.
* On an M-series laptop with 8 threads the first quarter of the recursion (order 4517 of 18070) took 46 min,
  so expect a few hours per prime; the log prints one line per recursion half at depth ≤ 1.
* Output: "operator mod p: order 10, qN-deg D, q-degree E, T terms in C cells" and the JSON with the terms.
  The generic (spurious) row degree is ~1500; the true operator must come out with a smaller degree and pass the
  8 held-out windows (printed as `held-out verification`). If no exact row survives, increase `--windows`
  (values to N = 70 allow up to 56) or rerun with `--dmax=72 --cells=8_5_cells10_m30.json` (cheaper, smaller box).

## More primes and the integer operator

Repeat with `--prime=1`, `--prime=2`, … (NTT primes below 2^31, listed in `pmbasis.py`); each run is independent
and can go on a separate machine. Then, on a machine with Sage:

    sage -python crt_pm.py 8_5_recA.json 8_5_pm_m42_p0.json 8_5_pm_m42_p1.json ...

which CRTs the coefficients, rationally reconstructs, clears denominators and writes the rec_a.py format
(`coefficients: [[b, j, e, c]]`); the printed "largest coefficient N bits" tells whether more primes are needed
(the modulus must exceed about twice the coefficient size).

## GPU (cupy) backend — untested on real CUDA hardware, validated only through the shared numpy code path

Needs an fp64-capable NVIDIA card (V100 / A100 / H100; not T4, A10G, L4, L40S) and CUDA 12:

    pip install cupy-cuda12x numpy
    PM_BACKEND=cupy PM_GPU_MEM=8e9 python3 bench_kernels.py          # two-minute kernel check, prints device and GFLOPS
    PM_BACKEND=cupy PM_GPU_MEM=8e9 python3 pmbasis.py 6_1_cjones.json 5 --dmax=28 --windows=36 --out=6_1_gpu.json
    python3 compare_modp.py 6_1_gpu.json 6_1_pm.json                   # must print "proportional mod p: True"

`PM_GPU_MEM` is the device-memory budget (bytes) for one resident transform; keep it at most half the card's memory.
On the GPU the NTT runs as one fused CUDA kernel per stage (Barrett reduction, `PM_NTT=fused`, the default there);
`PM_NTT=elementwise` falls back to plain cupy operations if the kernel fails to compile on an unusual toolkit.
The fused kernel's arithmetic is verified against a pure-Python mirror, but it has not run on real CUDA hardware:
the `bench_kernels.py` roundtrip line and the 6_1 comparison are the acceptance tests.
The 6_1 fit is the end-to-end calibration: 734-term operator, 510 s on the development laptop with 8 CPU threads;
its time on the new machine divided by 510 s is the scaling factor for the 8_5 run (about 4 h per prime here).
Then the 8_5 command from above with `PM_BACKEND=cupy`.  On the GPU backend `PM_THREADS` is irrelevant and
`PM_MEM` only bounds host-side buffers.

## CPU knobs and concurrency

* `--windows=40` instead of 52 halves the order (about 2x cheaper; spurious row degree ~870, still well above the
  expected true degree of a few hundred; the held-out check reports any failure).
* `--dmax=72 --cells=8_5_cells10_m30.json` (487 cells) is about 2x cheaper than the 619-cell box but assumes the
  content of A-hat has M^2-degree <= 30; if no exact row survives, rerun with the 619-cell box.
* Primes are independent processes: run k of them concurrently with k <= min(RAM/10 GB, cores/8, bandwidth/60 GB/s),
  each with `PM_THREADS=8` and `OPENBLAS_NUM_THREADS=1` (or `MKL_NUM_THREADS=1`) so BLAS does not oversubscribe.
* Prefer AVX-512 CPUs (c7i/c7a) and count physical cores, not vCPUs.

## RunPod launcher (A100 80 GB community pods)

`runpod/launch.py` + `runpod/pod_run.sh`: a pilot prime, then a batch of reduced primes on the pilot's cells, each pod
running several primes concurrently and removing itself when done; results go to an S3 prefix.

    pip install runpod awscli
    export RUNPOD_API_KEY=... AWS_ACCESS_KEY_ID=... AWS_SECRET_ACCESS_KEY=... AWS_DEFAULT_REGION=...
    aws s3 cp jonesrec_8_5_pmbasis.tar.gz s3://mybucket/jonesrec/
    python3 runpod/launch.py pilot --bucket s3://mybucket/jonesrec                             # 1 pod, prime 0, W=52
    python3 runpod/launch.py status
    python3 runpod/launch.py collect --bucket s3://mybucket/jonesrec --dest 8_5_primes      # once 8_5_pm_p0.json is there
    python3 runpod/launch.py batch --bucket s3://mybucket/jonesrec --pilot 8_5_pm_p0.json --primes 1-12 --pods 2 --par 6 --windows 39
    python3 runpod/launch.py collect --bucket s3://mybucket/jonesrec --dest 8_5_primes
    sage -python crt_pm.py 8_5_recA.json 8_5_primes/8_5_pm_p*.json                          # locally

`--dry-run` prints the pod specifications without creating anything.  The pod image is RunPod's PyTorch/CUDA 12.4
image; `pod_run.sh` installs numpy, cupy and awscli at boot, fetches the package and, for the batch, the pilot file
(`--cells-from`), runs its primes `PAR` at a time with `PM_GPU_MEM = 80e9/(PAR+1)`, uploads every result and log as it
lands, and calls `runpodctl remove pod` at the end.  `pod_run.sh` also runs locally (`SKIP_INSTALL=1 PM_BACKEND=numpy
PYTHON="sage -python"`, local paths instead of s3://); the 5_2 inputs are in the package for that test, which passes
end to end (pilot, batch on the pilot's cells, CRT equal to the reference operator).
