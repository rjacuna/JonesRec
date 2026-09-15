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
