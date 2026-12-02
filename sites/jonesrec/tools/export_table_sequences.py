"""Add the initial Jones and Habiro values to the Rolfsen atlas (sage -python).

Keep the diagram used by each record. For JonesRec knots use the original
stored Jones sequence. For other knots use the signed KnotInfo planar diagram
and check the resulting ordinary Jones polynomial against the tabulation.
"""
import base64
import csv
from collections import defaultdict
import gzip
import json
from pathlib import Path

import database_knotinfo
from sage.all import latex
from spherogram import Link

from export_objects import OUT, ROOT, asset, compact, laurent, parse_poly, read_database
from aj.qholo import habiro_C_exact
from aj.pretty import to_Q
from jonesrec._jones_evaluation import recurrence_groups, recurrence_step


def polynomial(terms):
    value = laurent(terms)
    record = {'n': len(terms), 'terms': [[int(e), str(c)] for e, c in sorted(terms.items())]}
    if len(terms) <= 18:
        record['tex'] = str(latex(value))
    return record


def check_expansion(jones, coefficients):
    """Substitute the exported coefficients back at each source color."""
    ring = laurent({}).parent()
    q = ring.gen()
    cs = [ring(c) for c in coefficients]
    for n, value in enumerate(jones, 1):
        factor, total = ring.one(), ring.zero()
        for k in range(n):
            total += factor * cs[k]
            j = k + 1
            factor *= q**n + q**-n - q**j - q**-j
        if total != ring(value):
            raise ValueError(f'Failed Habiro recomposition at color {n}')



def validated_recurrence(ops, db, knot, entry, kind, coefficients):
    public, stored = ('A', 'A') if kind == 'J' else ('H', 'C')
    display = entry.get('operators', {}).get(public)
    if not display or not display['order']:
        return None
    order, revision = display['order'], display['revision']
    row = ops.execute('SELECT coeffs, valid FROM ops WHERE id=? AND knot=? AND kind=?',
                      (revision, knot, stored)).fetchone()
    if not row or not row['valid']:
        return None
    if kind == 'J':
        tail = db.execute('SELECT n, value FROM honest WHERE knot=? ORDER BY n DESC LIMIT ?',
                          (knot, order + 2)).fetchall()[::-1]
        if len(tail) != order + 2 or tail[-1][0] - tail[0][0] != order + 1:
            return None
        first = tail[0][0]
        values = [parse_poly(r[1]) for r in tail]
    else:
        if len(coefficients) < order + 2:
            return None
        first = len(coefficients) - order - 2
        values = coefficients[first:]
    cells = {(b, j, e): c for b, j, e, c in json.loads(row['coeffs'])}
    # recurrence_step uses q^(index-order-1). Use the exported Q convention
    # and translate the target so this is the index of the first seed.
    groups = recurrence_groups({'order': order, 'coefficients':
        [(*cell, c) for cell, c in to_Q(cells, stored).items()]})
    try:
        for start in (0, 1):
            if recurrence_step(first+order+start+1, groups, values[start:start+order]) != values[start+order]:
                return None
    except (ArithmeticError, ZeroDivisionError):
        return None
    return revision


def main():
    path = next(Path(database_knotinfo.__file__).parent.rglob('knotinfo_data_complete.csv'))
    original = json.loads((ROOT / 'jonesrec/habiro_values.json').read_text())
    groups = defaultdict(dict)
    mirror_ids = []
    recurrences = {}
    manifest_path = OUT / 'manifest.json'
    manifest = json.loads(manifest_path.read_text())
    catalog = manifest['knots']
    # Preserve the longer Habiro prefixes from the original Jones Recurrence
    # cache. For other stored sequences show the first sixteen coefficients.
    legacy_max = {'6_1': 30, '6_3': 20, '7_2': 30, '8_1': 30}
    stored_count = diagram_count = habiro_total = 0
    with read_database('jonesrec.sqlite') as db, read_database('jonesrec_ops.sqlite') as ops, path.open() as handle:
        rows = csv.DictReader(handle, delimiter='|')
        next(rows)
        for row in rows:
            crossings = int(row['crossing_number'])
            knot = row['name']
            if crossings == 0 or crossings > 10:
                continue
            # The table displays a bounded prefix of the exact Habiro inversion.
            entry = catalog.get(knot, {})
            habiro_order = entry.get('operators', {}).get('H', {}).get('order', 0)
            limit = max(16, legacy_max.get(knot, 0)+1, habiro_order+2)
            if not habiro_order:
                # With no recurrence for C, export the inversion of the full known J prefix.
                limit = max(limit, max(entry.get('colors', ()), default=0))
            source = list(db.execute('SELECT n, value FROM honest WHERE knot=? AND n<=? ORDER BY n',
                                     (knot, limit)))
            reference = laurent(row['jones_polynomial'].strip().replace('t', 'q'))
            if source:
                if [s[0] for s in source] != list(range(1, len(source)+1)):
                    raise ValueError(f'Nonconsecutive colors for {knot}')
                jones = [parse_poly(s[1]) for s in source]
                if laurent(jones[1]) != reference:
                    if laurent(jones[1]) != laurent({-e: c for e, c in reference.dict().items()}):
                        raise ValueError(f'Unrecognized Jones normalization for {knot}')
                    mirror_ids.append(knot)
                extra_j = {}
                stored_count += 1
            else:
                link = Link(json.loads(row['pd_notation']))
                terms = link.jones_polynomial(new_convention=False).dict()
                if reference != laurent(terms):
                    raise ValueError(f'The diagram and tabulated Jones polynomial disagree for {knot}')
                jones = [{0: 1}, terms]
                extra_j = {n: polynomial(j) for n, j in enumerate(jones,1)}
                diagram_count += 1
            coefficients = habiro_C_exact(jones)
            check_expansion(jones, coefficients)
            eligible = {kind: revision for kind in ('J', 'C')
                        if (revision := validated_recurrence(ops, db, knot, entry, kind, coefficients))}
            if eligible:
                recurrences[knot] = eligible
            for k, old_value in original.get(knot, {}).items():
                if laurent(coefficients[int(k)]) != laurent(old_value):
                    raise ValueError(f'Conflicting stored C({k}) for {knot}')
            groups[knot if source else 'first-colors'][knot] = {'J': extra_j, 'C': {i: polynomial(c) for i,c in enumerate(coefficients)}}
            habiro_total += len(coefficients)
    if stored_count + diagram_count != 249:
        raise ValueError('Incomplete Rolfsen table')
    for key, group in groups.items():
        packed = base64.b64encode(gzip.compress(compact(group).encode(), mtime=0)).decode()
        asset('table', key, packed)
    asset('', 'recurrences', recurrences)
    manifest['knotInfoMirrors'] = mirror_ids
    asset('', 'manifest', manifest)
    manifest_path.write_text(compact(manifest) + '\n')
    print(f'{stored_count} stored sequences, {diagram_count} diagram polynomials, {habiro_total} checked Habiro coefficients')


if __name__ == '__main__':
    main()
