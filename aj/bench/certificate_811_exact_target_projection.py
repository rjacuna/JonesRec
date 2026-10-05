#!/usr/bin/env python3
"""Project the unchanged raw Ahat at exact rational q,N, keeping H symbolic.

Run this potentially substantial arithmetic through aj/memory_guard.py.
This is a characteristic-zero projection diagnostic, not an all-parameter
annihilation proof. A nonzero remainder can require further source relations.
"""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys
import time

from certificate_811_second_reduction import (
    target_packet, reduce, evaluate, zrow, add, scale, rowmul, root,
    whole_target_interior, whole_target_endpoint, moment_h_closure,
    endpoint_restriction, endpoint_evaluated_row,
    endpoint_explicit_row,
)

ROOT=Path(__file__).resolve().parents[2]
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def encode_scalar(x):
    x=F(x)
    return [str(x.numerator),str(x.denominator)]


def encode_row(row):
    return [encode_scalar(x) for x in row]


def encode_packet(packet):
    return dict(poly=[encode_row(row) for row in packet['poly']],
                poles=[dict(key=list(key),row=encode_row(row))
                       for key,row in sorted(packet['poles'].items()) if any(row)])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--q',default='2')
    parser.add_argument('--N',default='3')
    parser.add_argument('--output',type=Path,
                        default=ROOT/'out/qholo/811_direct_symbolic/exact_target_projection.json')
    args=parser.parse_args()
    sys.set_int_max_str_digits(0)
    q,N=F(args.q),F(args.N)
    start=time.monotonic()
    def phase(name,**fields):
        print(json.dumps(dict(phase=name,seconds=time.monotonic()-start,**fields)),flush=True)
    path=ROOT/'out/qholo/8_11_ahat.json'
    data=path.read_bytes()
    sha=hashlib.sha256(data).hexdigest()
    if sha!=RAW_SHA:raise ValueError('raw operator differs from the pinned source')
    raw=json.loads(data)
    del data
    order=raw['order']
    if order!=13:raise ValueError('unexpected operator order')
    powers_q={e:q**e for e in {row[2] for row in raw['coefficients']}}
    powers_N={j:N**j for j in {row[1] for row in raw['coefficients']}}
    coefficients=[F(0)]*(order+1)
    for r,j,e,c in raw['coefficients']:
        coefficients[r]+=c*powers_q[e]*powers_N[j]
    if not coefficients[-1]:raise ValueError('singular normalized operator specialization')
    coefficients=[c/coefficients[-1] for c in coefficients]
    phase('raw_operator_evaluated',monomials=len(raw['coefficients']))
    del raw,powers_q,powers_N
    initial=target_packet(q,N,coefficients)
    holdouts=[F(2,7),F(3,11)]
    for H in holdouts:
        if evaluate(q,N,H,initial)!=whole_target_interior(q,N,H,coefficients):
            raise ArithmeticError('H-rational reconstruction failed an exact holdout')
    phase('exact_H_target_reconstructed',nodes=5*order+4)
    reduced,endpoint,profiles=reduce(q,N,initial,order)
    endpoint=add(endpoint,whole_target_endpoint(q,N,coefficients))
    phase('exact_second_reduction_complete',profiles=len(profiles))
    for H in holdouts:
        rhs=evaluate(q,N,H,reduced)
        for key,multiplicity,v in profiles:
            if key[0]=='degree':
                f=lambda x:x**(key[1]-2)*(1-x)**2
            else:
                R=root(q,N,key)
                f=lambda x:(1-x)**2/(1-x/R)**multiplicity
            delta=add(rowmul(scale(f(q*H),v),moment_h_closure(q,N,H)),scale(-f(H),v))
            rhs=add(rhs,delta)
        if rhs!=evaluate(q,N,H,initial):
            raise ArithmeticError('second reduction failed an exact holdout')
    record=dict(raw_sha256=sha,q=encode_scalar(q),N=encode_scalar(N),
                producer_sha256={name:hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
                                 for name in ('certificate_811_exact_target_projection.py',
                                              'certificate_811_second_reduction.py',
                                              'certificate_811_spectral_normalform.py',
                                              'certificate_811_manual_source12.py')},
                coefficient_field='Q after exact rational q,N specialization; H remains symbolic',
                normalized_operator=encode_row(coefficients),initial=encode_packet(initial),
                reduced=encode_packet(reduced),endpoint=encode_row(endpoint),
                endpoint_nine_states=encode_row(endpoint_restriction(q,N,endpoint)),
                endpoint_seven_states=encode_row(endpoint_evaluated_row(q,N,endpoint)),
                endpoint_explicit_sequences=encode_row(endpoint_explicit_row(q,N,endpoint)),
                profiles=[dict(key=list(key),order=m,row=encode_row(v)) for key,m,v in profiles],
                exact_holdouts_passed=len(holdouts),all_parameter_identity_proved=False,
                annihilation_proved=False)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(record,separators=(',',':'))+'\n')
    phase('checkpoint_written',path=str(args.output),
          nonzero_polynomial_coordinates=sum(bool(x) for row in reduced['poly'] for x in row),
          nonzero_pole_coordinates=sum(bool(x) for row in reduced['poles'].values() for x in row),
          nonzero_endpoint_coordinates=sum(bool(x) for x in endpoint),annihilation_proved=False)


if __name__=='__main__':
    main()
