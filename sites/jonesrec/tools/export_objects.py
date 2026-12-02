"""Export JonesRec's stored polynomials and selected operator revisions for the static atlas.

Run with sage -python. Reads the same SQL records as Knot.J() and Knot.operator(),
plus the explicitly labelled recurrence extensions in out/*_cjones_ext.json.
Direct shards store exact decimal strings. The historical 6_2 extension uses
a reversible Habiro expansion; the build compares every decoded coefficient
against its original copy using SHA-256 of canonical "exponent:integer\n" pairs.
"""
import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

SITE = Path(__file__).resolve().parents[1]
ROOT = SITE.parents[1]
OUT = SITE / 'dist/assets/objects'
sys.path[:0] = [str(ROOT), str(ROOT / 'aj')]
from aj.jdb import parse_poly
from aj.pretty import to_Q
from jonesrec import Operator
from jonesrec._algebra import laurent
from sage.all import latex
from offline_objects import pack_records

SEGMENT = 2048
SHARD_SIZE = 172_500


def compact(value):
    return json.dumps(value, separators=(',', ':'), ensure_ascii=True)


def asset(directory, name, value):
    path = OUT / directory / (name + '.js')
    path.parent.mkdir(parents=True, exist_ok=True)
    key = f'{directory}/{name}' if directory else name
    path.write_text(f'JRObjectAsset({compact(key)},{compact(value)});\n')


def read_database(name):
    path = ROOT / 'out' / name
    db = sqlite3.connect(path.as_uri() + '?mode=ro', uri=True)
    db.row_factory = sqlite3.Row
    return db


class Shards:
    def __init__(self, knot):
        self.knot = knot
        self.number = 0
        self.size = 0
        self.records = []

    def flush(self):
        if self.records:
            path = OUT / self.knot / f'p{self.number}.bin'
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(pack_records(self.records))
            self.number += 1
            self.size = 0
            self.records = []

    def polynomial(self, terms):
        ordered = sorted((e,c) for e,c in terms.items() if c)
        result = {'n': len(ordered), 'parts': []}
        if len(ordered) <= 18:
            result['tex'] = str(latex(laurent(dict(ordered))))
        for start in range(0, len(ordered), SEGMENT):
            group = ordered[start:start+SEGMENT]
            # Dense stretches store the exponent only once. Include isolated
            # zeroes when this costs fewer bytes than opening a new stretch.
            runs = []
            coefficients = []
            previous = None
            for e, c in group:
                gap = e-previous-1 if previous is not None else 3
                if gap > 2:
                    if coefficients:
                        runs.append([first, ','.join(coefficients)])
                    coefficients = []
                    first = e
                else:
                    coefficients.extend(['0'] * gap)
                coefficients.append(str(c))
                previous = e
            runs.append([first, ','.join(coefficients)])
            packed = gzip.compress(compact(runs).encode(), compresslevel=5, mtime=0)
            if self.size + len(packed) > SHARD_SIZE:
                self.flush()
            result['parts'].append([self.number, len(self.records)])
            self.records.append(packed)
            self.size += len(packed)
        return result


def operators(db, knot, shards):
    results = {}
    for public, stored in [('A','A'), ('H','C')]:
        row = db.execute('SELECT * FROM ops WHERE knot=? AND kind=? '
                         'ORDER BY valid DESC,ord,terms,id DESC LIMIT 1', (knot, stored)).fetchone()
        if row is None:
            continue
        cells = json.loads(row['coeffs'])
        # Same x -> Q change as Operator.from_record; H uses the Habiro index k.
        entries = to_Q({(b,j,e):c for b,j,e,c in cells}, stored)
        meta = {'order': row['ord'], 'terms': row['terms'], 'revision': row['id']}
        if row['terms'] <= 30:
            operator = Operator.from_record({'order': row['ord'], 'coefficients':cells}, operator_class=public)
            meta['tex'] = str(operator.pretty(style='latex'))
        degrees = {}
        for (b,j), same in itertools.groupby(sorted(entries), key=lambda x:x[:2]):
            poly = {k[2]: entries[k] for k in same}
            degrees.setdefault(b,{})[j] = shards.polynomial(poly)
        assert sum(p['n'] for row in degrees.values() for p in row.values()) == meta['terms']
        meta['degrees'] = degrees
        results[public] = meta
    return results


def archive_metadata(poly):
    terms = sorted((e,c) for e,c in poly.items() if c)
    if not terms:
        raise ValueError("Unexpected zero color in 6_2 archive")
    canonical = ''.join(f'{e}:{c}\n' for e,c in terms).encode('ascii')
    return {'n':len(terms), 'bits':max(abs(c).bit_length() for _,c in terms),
            'lo':terms[0][0], 'hi':terms[-1][0], 'sha256':hashlib.sha256(canonical).hexdigest()}


def habiro_codec(db, knot, jones):
    from qholo import habiro_C_exact
    order, encoded = db.execute(
        "SELECT ord,coeffs FROM ops WHERE knot=? AND kind='C' ORDER BY valid DESC,ord,terms,id DESC LIMIT 1",
        (knot,)).fetchone()
    cells = json.loads(encoded)
    if [r for r in cells if r[0] == order] != [[order,0,0,1]]:
        raise ValueError("This Habiro recurrence does not have unit leading coefficient")
    seeds = habiro_C_exact([parse_poly(jones[n]) for n in range(1,order+1)])
    return {'seeds':[[[int(e),int(c)] for e,c in sorted(poly.items()) if c] for poly in seeds],
            'action':[[b,j,e,-c] for b,j,e,c in cells if b<order]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--knot', action='append', help='refresh one knot, keeping other atlas records')
    args = parser.parse_args()
    seq = read_database('jonesrec.sqlite')
    ops = read_database('jonesrec_ops.sqlite')
    habiro = json.loads((ROOT/'jonesrec/habiro_values.json').read_text())
    knots = sorted({r[0] for r in seq.execute('SELECT DISTINCT knot FROM honest')} |
                   {r[0] for r in ops.execute("SELECT DISTINCT knot FROM ops WHERE kind IN ('A','C')")})
    manifest_path = OUT / 'manifest.json'
    manifest = json.loads(manifest_path.read_text()) if args.knot else {}
    coverage = manifest.get('knots', {})
    if args.knot:
        if missing := set(args.knot) - set(knots):
            parser.error('no stored data for ' + ', '.join(sorted(missing)))
        knots = sorted(set(args.knot))
    for knot in knots:
        shards = Shards(knot)
        jones = {}
        stored = dict(seq.execute('SELECT n,value FROM honest WHERE knot=? ORDER BY n', (knot,)))
        for n, value in stored.items():
            jones[n] = shards.polynomial(parse_poly(value))
        extra = []
        archived = {}
        path = ROOT / f'out/{knot}_cjones_ext.json'
        if path.exists():
            extension = json.loads(path.read_bytes())['values']
            for index, record in extension.items():
                n = int(index)
                value = record['J_normalised_q']
                if n in stored:
                    if stored[n] != value and parse_poly(stored[n]) != parse_poly(value):
                        raise ValueError(f'Conflicting J({n}) for {knot}: {path}')
                else:
                    if 'recurrence-extended' not in str(record.get('source')):
                        raise ValueError(f'Unknown extension provenance for {knot} {n}')
                    polynomial = parse_poly(value)
                    if knot == '6_2':
                        jones[n] = archived[n] = archive_metadata(polynomial)
                    else:
                        jones[n] = shards.polynomial(polynomial)
                    extra.append(n)
            del extension
        hvalues = {int(k):shards.polynomial({int(e):int(c) for e,c in laurent(v).dict().items()})
                   for k,v in habiro.get(knot, {}).items()}
        records = operators(ops, knot, shards)
        shards.flush()
        meta = {'J':jones, 'C':hvalues, 'operators':records, 'extended':sorted(extra)}
        if archived:
            meta['habiroCodec'] = habiro_codec(ops, knot, stored)
            subprocess.run(['node', str(SITE/'tools/export_objects_verify.cjs')],
                           input=compact({'codec':meta['habiroCodec'],'records':archived}),text=True,check=True)
        asset(knot, 'meta', meta)
        # Earlier layouts can have additional obsolete generated data shards.
        for old in (OUT/knot).glob('p[0-9]*.*'):
            suffix = old.stem[1:]
            if suffix.isdigit() and (old.suffix == '.js' or (old.suffix == '.bin' and int(suffix) >= shards.number)):
                old.unlink()
        coverage[knot] = {'colors':sorted(jones), 'habiro':sorted(hvalues), 'extended':sorted(extra),
                          'operators':{k: {s:v[s] for s in ('order','terms','revision')} for k,v in records.items()}}
        print(knot, len(jones), len(records), shards.number, flush=True)
    manifest.update(schema='jonesrec.objects.v1', segment=SEGMENT, knots=coverage)
    asset('', 'manifest', manifest)
    manifest_path.write_text(compact(manifest) + '\n')


if __name__ == '__main__':
    main()
