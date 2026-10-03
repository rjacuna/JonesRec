"""Pin the 17 replayed local coefficient classes and their literal 44-row aliases.

Alias equality is equality of original source circuits, not a sampled rank or
a claim about finite-source transport. Historical guard statuses are included
without pretending that an unmeasured lightweight reader has a zero footprint.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
SCHEMA='actual_physical_e0_second_primitive_source_schema.json'
FIRST='actual_physical_first_C44_original_compact_comparison.json'
PINS={SCHEMA:'92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d',
      FIRST:'d17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5'}
HISTORICAL={
0:('95db5176-30b6-4057-82fa-a6a30dcbf12a',None),
2:('9014af1e-5008-48b0-9814-2aa523505596',None),
4:('f2ae3691-406b-4173-a222-0a8153488b5d',None),
6:('8fe9d0a4-8237-4c63-bacf-c07471b46850',None),
8:('4f9354a5-3fec-498d-ae7a-8597b31ef978',None),
10:('0588f674-b90e-4c2c-8330-8d70f4660ea1','2252810e-5afc-4079-8afa-f50c54040780'),
12:('060d4fb4-e9f6-4dac-86eb-65706e5766df',None),
14:('718e627d-1318-4bc9-b054-91af77212066','fb3e9ab1-2215-482d-8054-56663c13adc3'),
18:('42da4853-425f-49d6-9cc4-3b9038d54b60','749b375d-bdfc-4963-98d9-0cc5aea88aa5'),
22:('f952b1a1-6fd8-41ff-a1ee-f756392faca9','9d3c61d2-71cd-4a4a-9490-7585a5815e46'),
24:('daac7c94-c0fc-4536-b2d0-e59ad9798948','eaaec139-ab03-4ee8-a2de-3e56c7fced6a')}


def pin(path):
    raw=path.read_bytes()
    return dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw))


def sources():
    data={}
    for name,want in PINS.items():
        p=OUT/name
        if pin(p)['sha256']!=want:
            raise ValueError('original source pin changed: '+name)
        data[name]=json.loads(p.read_text())
    return data[SCHEMA],data[FIRST]


def fingerprint(col,schema,first):
    basis={r[0]:r for r in schema['selected_B130_source44_shape_pointers94']}
    flux=dict(schema['original_F44_sparse32'])
    return dict(compact_first_kind=dict(first['exact_original36_to_compact3_map']).get(col),
        Cq_B=sorted([[f,basis[j][2]] for j,f in schema['original_Cq130_sparse94'] if basis[j][1]==col]),
        shifted_F_M=sorted([[flux[r['row']],r['fraction_id']] for r in schema['selected_original_M2_sparse86'] if r['column']==col]),
        old_F=flux.get(col))


def guard(col,role):
    if col in HISTORICAL:
        ident=HISTORICAL[col][role=='reader']
        if ident is None:
            return dict(measured=False,reason='Small independent Python readback ran without a guard; no footprint is inferred.')
        path=ROOT/'out'/f'memory_guard.jsonl.{ident}.status.json'
    else:
        old=json.loads((OUT/f'actual_physical_e0_second_local_coordinate{col:02d}_guard_record.json').read_text())
        path=Path(old[role+'_guard']['path'])
    status=json.loads(path.read_text())
    if status['state']!='finished' or status['max_bytes']!=6*1024**3 or status['swap_growth_bytes']!=0:
        raise ValueError('retained default guard is not a completed zero-added-swap child')
    return dict(measured=True,status=pin(path),peak_footprint_bytes=status['peak_footprint_bytes'],
        swap_growth_bytes=status['swap_growth_bytes'],state=status['state'])


def literal_signature(col,schema,first):
    """Independent equality by actual source-pointer expressions, not stored class IDs."""
    shapes=schema['literal_four_shapes'];rows=schema['selected_B130_source44_shape_pointers94']
    cq=dict(schema['original_Cq130_sparse94']);terms=[]
    for row in rows:
        j,c,shape=row[:3]
        if c==col:
            terms.append(['Cq_B',cq[j],shapes[shape]])
    fdict=dict(schema['original_F44_sparse32'])
    for m in schema['selected_original_M2_sparse86']:
        if m['column']==col:
            terms.append(['shifted_F_M',schema['original_nested_F44_catalog14'][fdict[m['row']]],m['fraction_id']])
    if col in fdict:
        terms.append(['old_F',schema['original_nested_F44_catalog14'][fdict[col]]])
    kind=dict(first['exact_original36_to_compact3_map']).get(col)
    terms.append(['negative_first',first['comparisons3'][kind]['compact_fraction'] if kind is not None else 0])
    return sorted(json.dumps(t,sort_keys=True,separators=(',',':')) for t in terms)


def check(data):
    schema,first=sources()
    if data['coordinate_alias_map44']!=[next(r['representative'] for r in data['classes17'] if c in r['coordinates']) for c in range(44)]:
        raise ValueError('literal alias map changed')
    seen=[]
    for r in data['classes17']:
        c=r['representative'];seen.extend(r['coordinates'])
        if c!=min(r['coordinates']) or r['source_fingerprint']!=fingerprint(c,schema,first):
            raise ValueError('original representative/source fingerprint changed')
        signature=literal_signature(c,schema,first)
        for a in r['coordinates']:
            if signature!=literal_signature(a,schema,first):
                raise ValueError('alias has different original signed coefficient circuits')
        for key in ['certificate','independent_readback']:
            if pin(Path(r[key]['path']))!=r[key]:
                raise ValueError('durable representative/readback changed')
        cert=json.loads(Path(r['certificate']['path']).read_text())
        report=json.loads(Path(r['independent_readback']['path']).read_text())
        if cert['coordinate']!=c or report['source']!=r['certificate'] or report['rejected_mutations']!=2:
            raise ValueError('independent report is not attached to this immutable representative')
        if not report['generic_QQ_coefficient_identity'] or report['ann_all_proved']:
            raise ValueError('incorrect coefficient/Ann scope')
        for role in ['producer','reader']:
            if r[role+'_guard']!=guard(c,role):
                raise ValueError('historical resource evidence changed')
    if sorted(seen)!=list(range(44)) or len(data['classes17'])!=17:
        raise ValueError('literal class coverage is not exactly44/17')
    return True


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--check',action='store_true')
    args=ap.parse_args();destination=OUT/'actual_physical_e0_second_local_classes_manifest.json'
    if not args.check:
        schema,first=sources();groups={}
        for c in range(44):
            f=fingerprint(c,schema,first);key=json.dumps(f,sort_keys=True)
            groups.setdefault(key,[]).append(c)
        records=[]
        for key,cols in sorted(groups.items(),key=lambda pair:min(pair[1])):
            c=min(cols);p=OUT/f'actual_physical_e0_second_local_coordinate{c:02d}.json'
            records.append(dict(representative=c,coordinates=cols,source_fingerprint=json.loads(key),
                certificate=pin(p),independent_readback=pin(p.with_name(p.stem+'_independent_readback.json')),
                profile=json.loads(p.read_text())['profile'],producer_guard=guard(c,'producer'),reader_guard=guard(c,'reader')))
        measured=[r[role+'_guard']['peak_footprint_bytes'] for r in records for role in ['producer','reader'] if r[role+'_guard']['measured']]
        data=dict(schema='actual.physical.e0.second.local.exact.classes.manifest.v1',
            sources=[pin(OUT/name) for name in PINS],classes17=records,
            coordinate_alias_map44=[next(r['representative'] for r in records if c in r['coordinates']) for c in range(44)],
            variables=['v','N','Y','Z'],generic_QQ_coefficient_coverage44=True,
            literal_source_circuit_alias_equality=True,independent_representative_readbacks17=True,
            signed_common_denominator_sum_zero_per_representative=True,
            guard_resource_summary=dict(maximum_measured_family_footprint_bytes=max(measured),
                all_measured_added_swap_bytes=0,unmeasured_small_reader_count=sum(not r['reader_guard']['measured'] for r in records)),
            kernel_coefficient_coverage44=False,actual_second_finite_source_law_proved=False,
            canonical_primitive_top_and_genuine_new_face_separate=True,no_full_M174_source_law_assumed=True,
            original_raw_operator_sha256='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
            raw_target_divided=False,source_zero_or_Ann_assumption_used=False,ann_all_proved=False)
        check(data)
        if destination.exists() and json.loads(destination.read_text())!=data:
            raise ValueError('preserve completed exact classes manifest')
        destination.write_text(json.dumps(data,indent=2)+'\n')
    data=json.loads(destination.read_text());check(data);rejected=0
    for mutate in [lambda d:d['coordinate_alias_map44'].__setitem__(2,0),
                   lambda d:d['classes17'][0]['coordinates'].append(2)]:
        changed=copy.deepcopy(data);mutate(changed)
        try:check(changed)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted source class mapping accepted')
    print(json.dumps(dict(manifest=pin(destination),representatives17=[r['representative'] for r in data['classes17']],
        covered_original_coordinates44=True,rejected_alias_mutations=rejected,
        guard_resource_summary=data['guard_resource_summary'],ann_all_proved=False)),flush=True)


if __name__=='__main__':
    main()
