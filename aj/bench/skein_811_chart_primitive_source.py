"""Compact primitive integral source export with explicit small scalar ratios.

Remove common constant contents from retained QQ polynomial representations.
Original canonical source denominator guards remain linked to their exact
input address; their positive constant units are not assumed kernel-bound.
"""
import argparse
from fractions import Fraction
import gzip
import hashlib
import json
import math
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
sys.path.insert(0,str(ROOT/'aj'))
from streaming_sage_pickle import load


def primitive(poly):
    terms=sorted(poly.dict().items());unit=1
    for e,c in terms:unit=math.lcm(unit,int(c.denominator()))
    values=[(tuple(e),int(c*unit)) for e,c in terms];content=0
    for e,c in values:content=math.gcd(content,c)
    if content<=0:raise ArithmeticError('nonzero source polynomial expected')
    primitive_terms=[[list(e),c//content] for e,c in values]
    if any(Fraction(int(c.numerator()),int(c.denominator()))!=Fraction(content,unit)*dict((tuple(e),z) for e,z in primitive_terms)[tuple(e)] for e,c in terms):
        raise ArithmeticError('primitive polynomial recomposition differs')
    return primitive_terms,Fraction(content,unit)


def evaluate(terms,p):return sum(c*pow(4,e[0],p)*pow(16,e[1],p) for e,c in terms)%p


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--output',type=Path,default=OUT/'skein_811_current239_primitive_source.json.gz');args=ap.parse_args()
    if args.output.exists():raise ValueError('preserve immutable primitive export')
    start=time.perf_counter();path=OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    source_sha=hashlib.sha256(path.read_bytes()).hexdigest()
    if source_sha!='df832ab9fdd8125cb71207d754326781ad4e85435d938d4d2195b9eddb064de8':raise ArithmeticError('literal source changed')
    B=load(str(path))['selected_rows'];leaves=[];ids={};addresses=[];p=1000003;mass_bits=0
    from sage.all import GF
    fp=GF(p)
    for (row,col),value in sorted(B.dict().items()):
        n,ns=primitive(value.numerator());d,ds=primitive(value.denominator());ratio=ns/ds
        a=[[e,c*ratio.numerator] for e,c in n];b=[[e,c*ratio.denominator] for e,c in d]
        # The original denominator is ds times its primitive integer polynomial.
        # Retain its address and nonzero scalar domain rather than a giant unit.
        if not evaluate(b,p):raise ArithmeticError('compact integral denominator singular at retained fiber')
        actual=fp(value.numerator().change_ring(fp)(fp(4),fp(16)))/fp(value.denominator().change_ring(fp)(fp(4),fp(16)))
        if evaluate(a,p)*pow(evaluate(b,p),-1,p)%p!=int(actual):raise ArithmeticError('compact specialization differs')
        key=json.dumps([a,b],separators=(',',':'))
        if key not in ids:
            ids[key]=len(leaves);leaves.append(dict(numerator=a,denominator=b,primitive_numerator=n,
               primitive_denominator=d,scalar_ratio=[ratio.numerator,ratio.denominator],
               denominator_at_retained_fiber=evaluate(b,p),sampled_fraction=int(actual)))
            mass_bits=max(mass_bits,sum(abs(c) for e,c in a).bit_length(),sum(abs(c) for e,c in b).bit_length())
        addresses.append(dict(row=int(row),column=int(col),fraction_leaf=ids[key],
            original_denominator_guard=dict(source_sha256=source_sha,row=int(row),column=int(col),
               primitive_denominator_nonzero_required=True,original_scalar_unit_positive=True,
               original_scalar_unit_kernel_bound=False)))
    report=dict(schema='811.current239.primitive.integral.source.interface.v1',source_sha256=source_sha,
       source_rows=239,ambient_columns=1319,addresses=len(addresses),unique_fraction_leaves=len(leaves),
       primitive_normalization_QQ_recomposition_exact=True,small_scalar_ratios_explicit=True,
       integral_polynomial_mass_bits_max=mass_bits,all_original_denominator_addresses_retained=True,
       original_scalar_unit_kernel_bindings_complete=False,earlier_source_primitive_pole_guards_also_required=True,
       sampled_prime=p,sampled_v=4,sampled_N=16,source_leaves_kernel_bound=False,
       generic_chart_bound_computed=False,generic_closure_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    with gzip.open(args.output,'wt') as stream:json.dump(dict(report=report,leaves=leaves,addresses=addresses),stream,separators=(',',':'))
    report['artifact_sha256']=hashlib.sha256(args.output.read_bytes()).hexdigest();report['artifact_bytes']=args.output.stat().st_size
    args.output.with_suffix('').with_suffix('.report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
