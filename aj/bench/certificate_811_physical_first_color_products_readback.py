"""Independent integer multiplication reader of first color canceled pairs."""
import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
ONE={(0,0,0,0):Fraction(1)}


def parse(raw):
    result={}
    for e,a,b in raw:
        if len(e)!=4 or any(type(i) is not int or i<0 for i in e) or tuple(e) in result:
            raise ValueError('first color cancellation polynomial indices differ')
        c=Fraction(int(a),int(b))
        if not c:
            raise ValueError('zero first color cancellation coefficient')
        result[tuple(e)]=c
    return result


def times(a,b):
    result={}
    for e,c in a.items():
        for f,d in b.items():
            k=tuple(x+y for x,y in zip(e,f))
            result[k]=result.get(k,Fraction(0))+c*d
            if not result[k]:
                del result[k]
    return result


def mon(*e):
    return {e:Fraction(1)}


def difference(a):
    return dict(a)|{(0,0,0,0):Fraction(-1)}


def same(a,b,why):
    if a!=b:
        raise ValueError(why)


def check(data,source):
    same(data['variables'],['v','N','Y','Z'],'first color variable ordering differs')
    same(data['original36_pointer_map'],source['exact_original36_to_compact3_map'],'original36 map differs')
    fs=dict(v=mon(1,0,0,0),N=mon(0,1,0,0),T=difference(mon(4,2,0,0)),
        C=difference(mon(6,4,0,0)),MZ=difference(mon(4,2,0,1)))
    same(set(fs),set(data['named_factors']),'first color cancellation factor inventory differs')
    for name,p in fs.items():
        same(parse(data['named_factors'][name]),p,'first color cancellation factor differs')
    recipes=[[['v',12],['N',8],['T',1],['MZ',1]],
        [['v',16],['N',10],['T',1],['MZ',1]],
        [['v',7],['N',4],['T',1],['C',1],['MZ',1]]]
    same(len(data['products3']),3,'first color product count differs')
    for kind,(r,o,expected) in enumerate(zip(data['products3'],source['comparisons3'],recipes)):
        same(r['kind'],kind,'first color representative ordering differs')
        same(r['original_column'],o['original_column'],'original first color coordinate differs')
        same(r['original_uncanceled_flat_fraction'],o['original_uncanceled_flat_fraction'],'literal original first color pair differs')
        same(r['compact_fraction'],o['compact_fraction'],'literal compact first color pair differs')
        q=r['cancellation_quotient']
        same(q['factors'],expected,'canceled original first color denominator factors differ')
        same([q['unit_numerator'],q['unit_denominator']],['1','1'],'original quotient rational unit differs')
        value=ONE
        for name,power in expected:
            for _ in range(power):
                value=times(value,fs[name])
        same(parse(q['polynomial']),value,'literal cancellation quotient polynomial differs')
        for part in ['numerator','denominator']:
            p=times(parse(r['compact_fraction'][part]),value)
            same(p,parse(r['original_uncanceled_flat_fraction'][part]),'compact polynomial times quotient differs from original')
            same(p,parse(r['compact_'+part+'_times_quotient']),'serialized exact product differs')
    return dict(unique_pairs=3,integer_product_comparisons=6,original_mapped_nonzero_coordinates=36)


def main():
    path=OUT/'actual_physical_first_C44_original_cancellation_products.json'
    raw=path.read_bytes();data=json.loads(raw)
    p=Path(data['source']['path']);source_raw=p.read_bytes()
    same(hashlib.sha256(source_raw).hexdigest(),data['source']['sha256'],'original first color comparison pin changed')
    source=json.loads(source_raw);counts=check(data,source)
    rejected=0
    for kind in range(3):
        changed=copy.deepcopy(data);changed['products3'][kind]['cancellation_quotient']['factors'][0][1]+=1
        try:check(changed,source)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted cancellation quotient accepted')
    report=dict(schema='actual.physical.first.color.original44.cancellation.independent.readback.v1',
        source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),**counts,
        rejected_mutations=rejected,independent_integer_parser_and_arithmetic=True,
        kernel_original_fraction_binding_complete=False,ann_all_proved=False)
    destination=path.with_name(path.stem+'_independent_readback.json')
    if destination.exists():
        same(json.loads(destination.read_text()),report,'preserve completed first color product reader')
    else:
        destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':
    main()
