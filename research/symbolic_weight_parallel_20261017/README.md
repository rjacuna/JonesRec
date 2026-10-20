# Bounded V channel-weight accumulation

Immutable successor to `symbolic_fusion_adaptive_20261017`. U's saved matrix and
raw-prefix reuse are retained. Only V's weight loop changes mathematically:
independent contiguous candidate batches return exact channel partial sums,
then one coordinator merges them in original batch order. Associativity in the
exact rational field gives the same weights; framing remains applied once.

Maximum two workers, one pending task per admitted slot, at most 32 candidate
states per batch, and a 4 MiB serialized input budget. Oversized single records
run locally after pending work drains. Workers receive only matching state
records and coefficients, never full left/right maps. Labels travel as plain
integer triples, since the internal tuple subclass cannot be pickled directly.

Admission uses available physical memory, a 4 GiB soft reserve, a 2 GiB estimated
incremental worker allowance and hysteresis. It drains to serial work instead of
killing/restarting workers for normal pressure. The existing 2 GiB emergency
checkpoint/stop guard and 18 GiB process-tree ceiling remain. Large individual
algebra allocations cannot be bounded in advance by the input-byte cap.

The checkpoint index is a fully merged contiguous candidate prefix. Failed or
cancelled in-flight work cannot advance it. Stops force publication of the last
merged prefix; normal checkpoints retain the 480-second interval. Existing
serial weight checkpoints remain compatible. Payload writes, source hashes,
immutable results, and U-first publication keep the existing verified formats.

Validation: four new unit tests cover exact batch accumulation, serial memory
fallback, recovery after a failed batch without double counting, and input-byte
bounds. Full generic U/V runs for 5_2 and 6_1 matched saved independent columns
and every matrix entry; no baseline was rerun. Small-case total times including
preparation and verification were 3.856s and 4.177s; these are correctness pilots,
not evidence of a speedup on 6_3. No AWS operation was performed.
