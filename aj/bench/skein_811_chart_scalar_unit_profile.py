"""Bounded profile of primitive per-polynomial and factored scalar units.

Do not construct giant globally-cleared packed certificates. A row scalar
normalization may preserve the source row space while reducing coefficient
height; its original invertibility would remain an explicit guard obligation.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from fractions import Fraction

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
sys.path.insert(0,str(ROOT/'aj'))
from streaming_sage_pickle import load


def primitive(poly):
    coeff=list(poly.dict().values());unit=1
    for c in coeff:unit=math.lcm(unit,int(c.denominator()))
    integers=[int(c*unit) for c in coeff];content=0
    for c in integers:content=math.gcd(content,c)
    if not content:content=1
    return unit,content,sum(abs(c//content) for c in integers).bit_length()


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path,default=OUT/'skein_811_current239_scalar_unit_profile.json');args=ap.parse_args()
    if args.output.exists():raise ValueError('preserve immutable profile')
    start=time.perf_counter();path=OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    if hashlib.sha256(path.read_bytes()).hexdigest()!='df832ab9fdd8125cb71207d754326781ad4e85435d938d4d2195b9eddb064de8':raise ArithmeticError('source changed')
    B=load(str(path))['selected_rows'];records=[];ratios={};complete=True
    for (row,col),value in sorted(B.dict().items()):
        if time.perf_counter()-start>60:complete=False;break
        Ln,gn,nmass=primitive(value.numerator());Ld,gd,dmass=primitive(value.denominator())
        ratio=Fraction(gn*Ld,gd*Ln)
        ratios.setdefault(int(row),[]).append(ratio)
        records.append(dict(row=int(row),column=int(col),primitive_numerator_mass_bits=nmass,
            primitive_denominator_mass_bits=dmass,scalar_numerator_bits=abs(ratio.numerator).bit_length(),
            scalar_denominator_bits=ratio.denominator.bit_length()))
    row_records=[]
    for row,values in sorted(ratios.items()):
        denominator=1
        for q in values:denominator=math.lcm(denominator,q.denominator)
        integers=[q.numerator*(denominator//q.denominator) for q in values];common=0
        for x in integers:common=math.gcd(common,x)
        scale=Fraction(common,denominator)
        row_records.append(dict(row=row,entries=len(values),row_scalar_numerator_bits=scale.numerator.bit_length(),
            row_scalar_denominator_bits=scale.denominator.bit_length(),
            rescaled_integer_coefficient_bits_max=max(abs(x//common).bit_length() for x in integers)))
    report=dict(schema='811.current239.scalar.units.profile.v1',addresses_profiled=len(records),complete=complete,
        primitive_numerator_mass_bits_max=max(r['primitive_numerator_mass_bits'] for r in records),
        primitive_denominator_mass_bits_max=max(r['primitive_denominator_mass_bits'] for r in records),
        scalar_numerator_bits_max=max(r['scalar_numerator_bits'] for r in records),
        scalar_denominator_bits_max=max(r['scalar_denominator_bits'] for r in records),
        row_rescaled_scalar_bits_max=max(r['rescaled_integer_coefficient_bits_max'] for r in row_records),
        worst_entries=sorted(records,key=lambda r:max(r['primitive_numerator_mass_bits'],r['primitive_denominator_mass_bits'],r['scalar_numerator_bits'],r['scalar_denominator_bits']),reverse=True)[:24],
        rows=row_records,new_source_matrix_created=False,source_rows_rescaled=False,
        generic_chart_bound_computed=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    args.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k not in ['rows','worst_entries']}),flush=True)


if __name__=='__main__':main()
