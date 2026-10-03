"""Independent integer specialization replay of compact source primitives.

Compare every literal source address to the immutable current239 fiber. This
checks no QQ→Fp hom and proves no generic source relations or Ann theorem.
"""
import argparse
import copy
import gzip
import hashlib
import json
import math
from pathlib import Path
import time

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def polynomial(terms,p):
    if type(terms) is not list:raise ArithmeticError('invalid polynomial')
    seen=set();result=0;mass=0
    for exponent,c in terms:
        if type(exponent) is not list or len(exponent)!=2 or any(type(e) is not int or e<0 for e in exponent) or type(c) is not int or c==0:
            raise ArithmeticError('invalid integer polynomial term')
        if tuple(exponent) in seen:raise ArithmeticError('duplicate exponent')
        seen.add(tuple(exponent));mass+=abs(c)
        result=(result+c*pow(4,exponent[0],p)*pow(16,exponent[1],p))%p
    return result,mass.bit_length()


def check(data,fiber):
    p=fiber['prime'];report=data['report']
    if report.get('schema')!='811.current239.primitive.integral.source.interface.v1' or report.get('original_scalar_unit_kernel_bindings_complete') is not False or report.get('source_leaves_kernel_bound') is not False:
        raise ArithmeticError('changed source proof scope')
    if report['sampled_prime']!=p or report['sampled_v']!=4 or report['sampled_N']!=16 or report['source_sha256']!=fiber['source']['sha256']:
        raise ArithmeticError('wrong source specialization')
    if type(report['source_rows']) is not int or report['source_rows']!=239 or type(report['ambient_columns']) is not int or report['ambient_columns']!=1319:
        raise ArithmeticError('wrong literal source dimensions')
    values=[];max_mass=0
    for leaf in data['leaves']:
        n,nmass=polynomial(leaf['numerator'],p);d,dmass=polynomial(leaf['denominator'],p)
        if type(leaf['denominator_at_retained_fiber']) is not int or not d or d!=leaf['denominator_at_retained_fiber']:raise ArithmeticError('nonzero integral denominator check differs')
        for key in ['primitive_numerator','primitive_denominator']:
            terms=leaf[key];polynomial(terms,p)
            if not terms or math.gcd(*(abs(c) for e,c in terms))!=1:
                raise ArithmeticError('primitive polynomial content differs')
        ratio=leaf['scalar_ratio']
        if type(ratio) is not list or len(ratio)!=2 or any(type(x) is not int or x<=0 for x in ratio) or math.gcd(*ratio)!=1:
            raise ArithmeticError('invalid primitive scalar ratio')
        if [[e,c*ratio[0]] for e,c in leaf['primitive_numerator']]!=leaf['numerator'] or [[e,c*ratio[1]] for e,c in leaf['primitive_denominator']]!=leaf['denominator']:
            raise ArithmeticError('factored scalar identity differs')
        value=n*pow(d,-1,p)%p
        if value!=leaf['sampled_fraction']:raise ArithmeticError('literal integral fraction differs')
        values.append(value);max_mass=max(max_mass,nmass,dmass)
    actual={};seen=set()
    for address in data['addresses']:
        row,col,index=address['row'],address['column'],address['fraction_leaf']
        if type(row) is not int or not 0<=row<239 or type(col) is not int or not 0<=col<1319 or type(index) is not int or not 0<=index<len(values):
            raise ArithmeticError('invalid source address')
        if (row,col) in seen:raise ArithmeticError('duplicate source address')
        seen.add((row,col));guard=address['original_denominator_guard']
        if guard['source_sha256']!=report['source_sha256'] or guard['row']!=row or guard['column']!=col or guard['primitive_denominator_nonzero_required'] is not True or guard['original_scalar_unit_positive'] is not True or guard['original_scalar_unit_kernel_bound'] is not False:
            raise ArithmeticError('original guard scope changed')
        if values[index]:actual[(row,col)]=values[index]
    expected={(row,col):value%p for row,entries in enumerate(fiber['source_basis_rows']) for col,value in entries if value%p}
    if actual!=expected:raise ArithmeticError('current239 source matrix readback differs')
    if max_mass!=report['integral_polynomial_mass_bits_max']:raise ArithmeticError('mass bound differs')
    return len(seen),len(values),max_mass


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--input',type=Path,default=OUT/'skein_811_current239_primitive_source_recomposition_checked.json.gz');ap.add_argument('--output',type=Path,default=OUT/'skein_811_current239_primitive_source_readback.json');args=ap.parse_args();start=time.perf_counter()
    if args.output.exists():raise ValueError('preserve immutable replay')
    with gzip.open(args.input,'rt') as stream:data=json.load(stream)
    fiber=json.loads((OUT/'skein_811_current239_chart_fiber.json').read_text());counts=check(data,fiber)
    changes=[]
    changed=copy.deepcopy(data);changed['leaves'][0]['numerator'][0][1]+=1;changes.append(changed)
    changed=copy.deepcopy(data);changed['addresses'][0]['fraction_leaf']=True;changes.append(changed)
    changed=copy.deepcopy(data);changed['addresses'][0]['row']=True;changes.append(changed)
    changed=copy.deepcopy(data);changed['leaves'][0]['scalar_ratio'][0]=True;changes.append(changed)
    changed=copy.deepcopy(data);changed['addresses'][0]['original_denominator_guard']['original_scalar_unit_kernel_bound']=True;changes.append(changed)
    changed=copy.deepcopy(data);changed['leaves'][0]['primitive_numerator'][0][1]=True;changes.append(changed)
    changed=copy.deepcopy(data);changed['leaves'][0]['primitive_numerator']=[[e,2*c] for e,c in changed['leaves'][0]['primitive_numerator']];changes.append(changed)
    for field in ['schema','original_scalar_unit_kernel_bindings_complete','source_leaves_kernel_bound']:
        changed=copy.deepcopy(data);changed['report'][field]=None;changes.append(changed)
    for changed in changes:
        try:check(changed,fiber)
        except ArithmeticError:pass
        else:raise ArithmeticError('mutated source primitive accepted')
    report=dict(schema='811.current239.primitive.source.integer.readback.v1',input_sha256=hashlib.sha256(args.input.read_bytes()).hexdigest(),
        source_addresses_checked=counts[0],fraction_leaves_checked=counts[1],integral_mass_bits_max=counts[2],
        source_specialization_compared_to_frozen239_bank=True,mutations_malformed_or_guard_drift_rejected=len(changes),
        rational_to_finite_field_hom_used=False,original_scalar_unit_kernel_bindings_complete=False,
        generic_source_relations_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    args.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
