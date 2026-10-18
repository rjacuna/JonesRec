# Full 6_2 certification on r8i, v1.37.1

Release commit `7c902ed9` makes largest-first scheduling the default for knot
certification. Saved arithmetic estimates define priority when available;
core power is the fallback. Matrix columns remain in their mathematical order.
The split-column experiment is not enabled.

The fresh r8i.8xlarge run evaluated all 32 saved best 6_2 diagrams: 20 slides,
six U columns and six V columns. It then constructed both matrices and checked
the forward longitude identities and stored annihilator exactly. All diagram
polynomials, U/V matrices and the forward matrix matched the saved references.
All six annihilation residuals were zero. No Hhat computation or independent
replay ran. The log confirms U was stored and exported before V was submitted.

| Measured stage | Seconds |
|---|---:|
| Slide evaluation | 0.961 |
| U column evaluation | 95.927 |
| V column evaluation | 89.761 |
| All evaluation and matrix construction/publication | 187.983 |
| Longitude identities and annihilation | 7.753 |
| Total computation | **195.736** |

These timings exclude interpreter/input loading and the final archive/upload.
The previous local largest-first run took 131.206 seconds: this cloud run was
1.492x slower. This is an observed configuration comparison, not an isolated
CPU comparison: the cloud used up to 16 workers, versus four locally, and a
different Sage/Python platform build. The U/V phases have only six independent
columns each and therefore use at most six workers.

The source archive checksum was verified on the host. The container had 32
vCPUs, a 232 GiB memory limit, no network access, and one-thread BLAS settings.
Checkpoint writes went to the persistent EBS volume; S3 was used for the final
archive after computation stopped. The 205,266,913-byte archive is available at
the S3 location in `cloud_receipt.json`. The source archive is retained beside it.
Both full polynomial result records and resumable checkpoints remain on EBS
at `/srv/jonesrec-benchmark/lpt-62-v1371/results` as well.

The host automatically uploaded results and shut down. EC2 subsequently
reported `stopped`. A separate 30-minute shutdown timer was installed before
launch; computation itself had a ten-minute bound.

`result.json`, `run.log`, `U.json` and `A_check.json` were recovered from the
archive prefix. The full archive remains remote; the local partial download
under `out/` is explicitly named `.partial`. No full-download integrity claim
is made. `cloud_receipt.json` records the confirmed S3 object size and ETag.

Local release checks: 19 parallel/scheduling tests, two frozen certification
tests and five enhanced-certification tests passed. The cloud run adds a fresh
complete 6_2 check using the default order, without an explicit ordering flag.
