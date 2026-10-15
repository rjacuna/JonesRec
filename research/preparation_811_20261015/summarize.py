"""Publish the verified preparation outcome; refuse partial evidence."""
from pathlib import Path
import json
from status import inspect
H=Path(__file__).resolve().parent;ROOT=H.parents[1]
rows=json.loads((H/'row_verification.json').read_text());prefix=json.loads((H/'prefix_verification.json').read_text());migration=json.loads((H/'migration_verification.json').read_text())
bundle=json.loads((H/'bundle_verification.json').read_text())
assert rows['complete'] and prefix['complete'] and migration['complete'] and bundle['complete']
family=rows['provenance']['family'];assert prefix['family']==migration['family']==family
assert bundle['family']==family
report=next(r for r in inspect(ROOT/'out/preparation_811_packed/family.sqlite') if r['family']==family)
assert report['complete'] and report['completed_slides']==52
benchmark=json.loads((H/'benchmark_summary_bytes.json').read_text())
archive_records={}
for path in sorted(H.glob('archive_receipts*.json')):
    receipt=json.loads(path.read_text());assert receipt['family']==family
    for record in receipt['records']:
        key=(record['diagram'],record['core_power'])
        if key in archive_records:assert archive_records[key]==record
        archive_records[key]=record
archives={'records':list(archive_records.values())}
summary={'complete':True,'knot':'8_11','family':family,'slides':52,'relations':26,'rank':14,'maximum_relation_degree':39,
         'kernel':'packed-polynomial-sharing','standalone_packed_updates':sum(r['result']['packed_updates'] for r in report['records']),
         'standalone_template_updates':sum(r['result']['template_updates'] for r in report['records']),
         'final_scalar_updates':sum(r['result']['final_scalar_updates'] for r in report['records']),
         'verified_reused_prefixes':len(prefix['records']),'source_equivalence_proofs':len(migration['proofs']),
         'benchmark':benchmark,'archived_stores':len(archives['records']),
         'archived_original_bytes':sum(r['bytes'] for r in archives['records']),
         'archive_bytes':sum(r['compressed_bytes'] for r in archives['records']),
         'U_V_matrices_computed':False,'annihilation_started':False,'global_minimum_proved':False}
a=benchmark['medians']['scalar'];b=benchmark['medians']['packed']
text=f'''# Complete slide preparation for 8 11

All 52 marked slide inputs were evaluated exactly: left and right at core powers 0 through 25. All 26 differences have the required degrees 14 through 39 and leading units, and the actual `SlideReducer` accepted them. U and V matrices and annihilation were not computed.

## Evaluation cost

Preparation defaults to exact polynomial sharing with packed Laurent coefficients. Three paired runs on the selected left power-2 slide gave median evaluation times of {a['seconds']:.2f} seconds for scalar sharing and {b['seconds']:.2f} seconds for packed sharing, a {100*benchmark['time_reduction_fraction']:.1f}% reduction. Median peak RSS was {a['peak_rss_bytes']/1e9:.3f} GB and {b['peak_rss_bytes']/1e9:.3f} GB, respectively. These are kernel timings with other family workers active; checkpoint writes and matrix construction are outside the timer.

Each input records packed operations, template additions, and final scalar operations separately. These units must not be conflated with scalar coefficient multiply-add counts. Per-input traces include their shared prefixes, so summing them repeats borrowed work.

## Recovery and verification

Results, source snapshots, checkpoint chunks, and migration proofs are immutable. Caps increase automatically. Exact, order-preserving prefix isomorphisms allow reuse between core powers; {len(prefix['records'])} completed slides used verified imported prefixes. Both decoder changes retain explicit source-equivalence proofs and preserve previous committed work.

The scalar-sharing and packed kernels match the 20 saved 5_2 reference outputs. Signed coefficients, widening, cancellation, interruption before commit, resumption, and corrupt checkpoints were tested. All selected 8_11 marked move paths, result hashes, source migrations, used prefix frontiers, relation degrees, and leading units were checked.

{len(archives['records'])} completed stores were archived losslessly with SHA-256 round-trip checks. The family result cache remains live; archived histories can be restored or read through verified temporary views.

## Use the prepared data

`results.json.gz` contains the inputs, exact polynomials, operation traces, and source manifest. `source_snapshot.json.gz` retains the exact source texts, and `MANIFEST.json` binds the code and artifacts by SHA-256. `matrix_inputs.py` loads the complete family and returns the prepared rows for `SlideReducer`. Use these rows with U/V data from the same recorded marked presentation family. The orders are best-found plans; no global minimum is claimed.

See `README.md` for commands, metric definitions, and recovery details. `row_verification.json`, `prefix_verification.json`, `migration_verification.json`, and `bundle_verification.json` contain the audit receipts.
'''
for name,value in [('summary.json',json.dumps(summary,indent=2)+'\n'),('RESULTS.md',text)]:
    p=H/name
    if p.exists():assert p.read_text()==value
    else:
        with p.open('x') as f:f.write(value)
print(json.dumps(summary,indent=2))
