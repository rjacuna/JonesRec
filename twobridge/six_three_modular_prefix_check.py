"""Compare the first reconstructed whole column with independent exact data."""
from fractions import Fraction
from sage.all import GF
from six_three_modular_moments import run
from six_three_fused_slide import reconstruct
from punctured_fusion import compile_morse
from le_geometry import peripheral
from six_three_trace_inputs import RUN
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export


def check(trace_task,prime=1000003,parameter=2):
    store=Store(DEFAULT_DB)
    if store.get(trace_task,'milestone',12) is None:raise ValueError('degree-twelve grid is not complete yet')
    diagram=compile_morse([peripheral(13,5,0)[0]],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2))
    field=GF(prime);a=field(parameter)
    values={(i,j):field(run(i,j,prime,parameter,diagram=diagram)['colored_pairings'][0])
            for i in range(13) for j in range(i+1)}
    p=reconstruct(values,12);y=p.parent().gen();u=p.parent().base_ring().gen()
    ref=store.get(RUN,'reconstruction','U:0');raw=store.get(ref['task'],'result',0)
    assert all(i%2==0 for e,i,j,c in raw)
    expected=sum(field(c)*a**e*u**(i//2)*y**j for e,i,j,c in raw)
    assert p==expected
    result={'schema':'six-three-modular-whole-empty-column-check-v1','trace_task':trace_task,
            'prime':prime,'parameter':parameter,'node_count':91,'exact_source_task':ref['task'],
            'exact_source_sha256':digest(raw),'entire_unreduced_polynomial_matches':True,
            'generic_quantum_peripheral_membership_proved':False}
    store.put(trace_task,'independent_check','whole_empty_column',result)
    print('SAVED',immutable_export('six_three_modular_empty_check',result),flush=True)
    return result


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--trace-task',required=True)
    args=parser.parse_args();check(args.trace_task)
