#!/usr/bin/env python3
"""Build the offline knot/manifold catalog with Sage's installed reference datasets.

Run with sage -python. The source SQLite tables, and SnapPy's packed HTW
projection codes, are read directly. No manifold or invariant is recomputed.
"""
import ast
import base64
import csv
import gzip
import json
import re
import shutil
import sqlite3
import zlib
from collections import defaultdict
from importlib.metadata import distribution, version
from pathlib import Path

import database_knotinfo
import snappy
import snappy_manifolds
from spherogram import Link
from spherogram.codecs import DTcodec
from spherogram.links.orthogonal import OrthogonalLinkDiagram

OUT = Path(__file__).resolve().parents[1] / 'dist/assets/records'
SHARD = 2048
PACKED_SHARD = 16384
FIELDS = {
    'three_genus': 'Seifert genus', 'determinant': 'Determinant',
    'signature': 'Signature', 'fibered': 'Fibered',
    'alexander_polynomial': 'Alexander polynomial', 'unknotting_number': 'Unknotting number',
    'bridge_index': 'Bridge index', 'braid_index': 'Braid index',
    'two_bridge_notation': 'Two-bridge notation', 'conway_notation': 'Conway notation',
    'arf_invariant': 'Arf invariant', 'symmetry_type': 'Symmetry type',
    'geometric_type': 'Geometric type',
}
SNAP = {'label': 'SnapPy manifold censuses', 'url': 'https://snappy.computop.org/censuses.html'}
KI = {'label': 'KnotInfo · Livingston & Moore', 'url': 'https://knotinfo.org/'}
HTW = {'label': 'Hoste–Thistlethwaite knot tables in SnapPy', 'url': 'https://snappy.computop.org/censuses.html#snappy.AlternatingKnotExteriors'}
LABELS = {'knots': 'Prime knots and unknot', 'HT_links': 'HT link exteriors',
          'link_exteriors': 'Rolfsen link exteriors', 'census_knots': 'Census knots',
          'ribbon_links': 'Ribbon link exteriors'}
COMMON = {'0_1': ['unknot', 'trivial knot'], '3_1': ['trefoil', 'trefoil knot'],
          '4_1': ['figure-eight', 'figure eight knot', 'figure 8'], '5_1': ['cinquefoil'],
          '5_2': ['three-twist knot'], '6_1': ['stevedore', "stevedore's knot"],
          '7_1': ['septafoil'], '8_19': ['T(3,4)'], '10_124': ['T(3,5)'],
          'K11n34': ['Conway knot'], 'K11n42': ['Kinoshita–Terasaka knot', 'Kinoshita-Terasaka']}


def write_shard(key, payload, packed=False):
    if not packed:
        raw = json.dumps(payload, separators=(',', ':'), ensure_ascii=False).encode()
        payload = zlib.compress(raw, level=8)
    (OUT / (key + '.bin')).write_bytes(payload)


def knotinfo():
    package = Path(database_knotinfo.__file__).parent
    path = next(package.rglob('knotinfo_data_complete.csv'))
    records, names, aliases = {}, {}, dict(COMMON)
    with path.open() as f:
        rows = csv.DictReader(f, delimiter='|')
        next(rows)  # The second line contains column labels.
        for row in rows:
            ht = 'K' + row['dt_name'].replace('_', '')
            if row['name'] == '0_1':
                ht = '0_1'
            knot = row['name'] if int(row['crossing_number']) <= 10 else ht
            names[ht] = knot
            identifiers = re.findall(r'\b(?:K\d+_\d+|[mstv]\d+|o\d+_\d+)\b',
                                     row['tetrahedral_census_name'])
            if identifiers:
                aliases[knot] = list(dict.fromkeys(aliases.get(knot, []) + identifiers))
            # Keep the paired DT and PD from the same source, including its handedness.
            attrs = [row[k].strip() for k in FIELDS]
            records[ht] = [attrs, json.loads(row['pd_notation'] or '[]'),
                           [int(v) for v in re.findall(r'-?\d+',row['dt_notation'])]]
    return records, names, aliases


def orthogonal_grid(pd):
    """Pack Spherogram/PLink grid vertices, oriented arrows and crossing order."""
    points, arrows, crossings = OrthogonalLinkDiagram(Link(pd)).plink_data()
    data = [len(points),len(crossings)]
    for i, ((x,y),(start,end)) in enumerate(zip(points,arrows,strict=True)):
        assert i == start and x % 10 == y % 10 == 0
        data.extend([x//10,y//10,end])
    for under,over,_,_ in crossings:
        data.extend([under,over])
    return base64.b64encode(bytes(data)).decode('ascii')


def compact_groups(count, get_name):
    """There are few contiguous crossing-number blocks in SnapPy's HTW sequence."""
    groups = []
    start = 0
    while start < count:
        match = re.fullmatch(r'(\d+)([an])1', get_name(start))
        crossings, kind = int(match[1]), match[2]
        lo, hi = start + 1, count
        prefix = f'{crossings}{kind}'
        while lo < hi:
            mid = (lo + hi) // 2
            if get_name(mid).startswith(prefix):
                lo = mid + 1
            else:
                hi = mid
        groups.append([crossings, kind, lo - start, start])
        start = lo
    return groups


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    info, names, aliases = knotinfo()
    snaproot = Path(snappy_manifolds.__file__).parent
    manifest = dict(shardSize=SHARD, packedShardSize=PACKED_SHARD, fields=list(FIELDS.values()),
                    collections=[], aliases=aliases, sources=[KI, SNAP, HTW],
                    versions={k: version(k) for k in ['database_knotinfo','snappy','snappy_manifolds']})
    rolfsen = {}
    with sqlite3.connect(next(snaproot.rglob('manifolds.sqlite'))) as con:
        con.row_factory = sqlite3.Row
        for row in con.execute('SELECT * FROM link_exteriors WHERE cusps=1'):
            rolfsen[row['name']] = dict(row)
    small = [['0_1','0_1',0,True]]
    sizes = {}
    knot_count = 1
    groups = []
    for code, side, klass, width in [('a','alternating',snappy.AlternatingKnotExteriors,8),
                                      ('n','nonalternating',snappy.NonalternatingKnotExteriors,10)]:
        table = klass()
        packed = gzip.decompress(next(Path(snappy.__file__).parent.rglob(side+'.gz')).read_bytes())
        assert len(packed) == width*len(table)
        for crossings, k, count, start in compact_groups(len(table),lambda i: table[i].name()):
            assert k == code
            groups.append([crossings,k,count])
            if crossings <= 14:
                continue
            for i in range(0,count,PACKED_SHARD):
                raw = packed[(start+i)*width:(start+min(i+PACKED_SHARD,count))*width]
                write_shard(f'p{crossings}{k}-{i//PACKED_SHARD}', zlib.compress(raw,8),packed=True)
        knot_count += len(table)
    manifest['groups'] = sorted(groups)
    manifest['knotCount'] = knot_count
    manifest['collections'].append({'id':'knots','label':LABELS['knots'],'count':knot_count})
    # HTLinkExteriors supplies precomputed triangulations through fourteen crossings.
    def geometry(r):
        return [r.get('volume'),r.get('tets'),r.get('cusps'),r.get('betti'),
                json.loads(r.get('torsion') or '[]'),r.get('triangulation'),r.get('DT')]

    unk = [None,None,1,1,[],None,None]
    write_shard('small-unk',[unk + [info['0_1']]])
    for db in sorted(snaproot.rglob('*.sqlite')):
        with sqlite3.connect(db) as con:
            con.row_factory = sqlite3.Row
            tables = [v[0] for v in con.execute("SELECT name FROM sqlite_master WHERE type='table' ORDER BY name")]
            for table in tables:
                if table == 'HT_links':
                    batches = defaultdict(list)
                    for row in con.execute("SELECT * FROM HT_links WHERE name LIKE 'K%' ORDER BY id"):
                        r = dict(row)
                        ht = r['name']
                        n, k, rank = re.fullmatch(r'K(\d+)([an])(\d+)',ht).groups()
                        n, rank = int(n),int(rank)
                        if n <= 10:
                            knot = names[ht]
                            small.append([knot,ht,n,k=='a'])
                            r = rolfsen[knot]
                        batch = batches[n,k]
                        assert len(batch) == rank-1
                        classical = info.get(ht)
                        if classical:
                            classical.append(orthogonal_grid(classical[1]))
                        batch.append(geometry(r) + [classical])
                    for (n,k), data in batches.items():
                        for pos in range(0,len(data),SHARD):
                            write_shard(f'k{n}{k}-{pos//SHARD}',data[pos:pos+SHARD])
                    query = "SELECT * FROM HT_links WHERE name LIKE 'L%' ORDER BY id"
                elif table in ('orientable_closed_census','nonorientable_closed_census'):
                    parent = table.replace('closed','cusped')
                    query = (f'SELECT f.*, c.triangulation, c.tets FROM {table} AS f '
                             f'JOIN {parent} AS c ON c.name=f.cusped ORDER BY f.id')
                else:
                    query = f'SELECT * FROM {table} ORDER BY id'
                index, data, part = [], [], 0
                for row in con.execute(query):
                    r = dict(row)
                    if 'name' not in r:
                        slope = f"({r['m']},{r['l']})"
                        r['name'] = r['cusped'] + slope
                        r['triangulation'] += slope
                    index.append(r['name'])
                    fields = geometry(r)
                    if table == 'octahedral_orientable_cusped_census':
                        # Some octahedral link codes are longer base64-like codes.
                        # Embed once in Spherogram; its local rotations fix handedness.
                        fields[6] = None
                        if r.get('DT') and r['DT'] != 'Null':
                            codec = DTcodec(r['DT'])
                            fields.extend([None, [codec.PD_code(),codec.code]])
                    elif table == 'ribbon_links':
                        # SnapPy itself takes this PD from the first certificate entry.
                        fields.extend([None,[ast.literal_eval(r['ribbon_cert'])[0],None],r['hyperbolic']])
                    data.append(fields)
                    if len(data) == SHARD:
                        write_shard(f'{table}-{part}',data)
                        part += 1
                        data = []
                if data:
                    write_shard(f'{table}-{part}',data)
                write_shard(f'{table}-names',index)
                label = LABELS.get(table, table.replace('_',' ').capitalize())
                manifest['collections'].append(dict(id=table,label=label,count=len(index)))
                sizes[table] = len(index)
    manifest['small'] = sorted(small,key=lambda r:tuple(map(int,r[0].split('_'))))
    manifest['total'] = sum(c['count'] for c in manifest['collections'])
    manifest['indexedKnotExteriors'] = sum(g[2] for g in groups if g[0]<=14)
    manifest['classicalCount'] = len(info)
    write_shard('catalog',manifest)
    dist = distribution('database_knotinfo')
    shutil.copyfile(dist.locate_file(next(p for p in dist.files if str(p).endswith('/LICENSE'))),OUT/'COPYING.txt')
    (OUT/'SOURCES.txt').write_text(
        f"KnotInfo, by Charles Livingston and Allison H. Moore, https://knotinfo.org/\n"
        f"Snapshot database_knotinfo {version('database_knotinfo')}, packaged by Sören Oehms, "
        "https://github.com/soehms/database_knotinfo (GPLv3).\n"
        f"SnapPy {version('snappy')}, by Marc Culler, Nathan Dunfield, Matthias Goerner, "
        f"and Jeffrey Weeks, https://snappy.computop.org/.\n"
        f"snappy_manifolds {version('snappy_manifolds')}, https://github.com/3-manifolds/snappy_manifolds. "
        "Manifold censuses and per-table author references: https://snappy.computop.org/censuses.html.\n"
        "HTW knot tables: Jim Hoste, Morwen Thistlethwaite, Jeff Weeks. Distributed with "
        "SnapPy in manifolds/HTWKnots; SnapPy and snappy_manifolds are GPLv2 or later.\n"
        "This catalog reindexes and compresses the source records. The HTW extension stores "
        "projections only. Classical projection layouts are derived from the KnotInfo PD using Spherogram’s PLink grid embedding.\n"
        "Dataset redistribution under GPLv3; see COPYING.txt. The original "
        "source datasets and exporter are sufficient to reproduce these shards.\n")
    shutil.copyfile(__file__,OUT/'export_records.py')
    print('Catalog:',manifest['total'],'rows;',knot_count,'knots including unknot;',
          manifest['indexedKnotExteriors'],'prime HT knot exteriors;',len(info),'KnotInfo rows.')
    print('Disk:',sum(p.stat().st_size for p in OUT.iterdir()),'bytes')

if __name__ == '__main__':
    main()
