"""Time exact verification and fixed-operator solving on the saved 8_9 H local pilot.

This is the e17/z18 source component, not the full Hhat. Denominator/support
are learned from a previously found certificate; this is not a discovery
benchmark. All remaining source labels and A stay symbolic.
"""
import argparse,json,signal,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import load
from habiro_source import compile_habiro
from knot_hypergeom import Term
from multitelescoping import from_knot_term


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--solve',action='store_true')
    ap.add_argument('--seconds',type=int,default=45)
    args=ap.parse_args()
    if args.seconds<=0: ap.error('positive time limit required')
    term=Term(compile_habiro([2,2,2,-1,2,-1,-1,2],4)).unit_lattice()
    p=from_knot_term(term.active_part(['z18']),'e17',['z18'])
    stored=load(str(ROOT/'out/holonomic_source/8_9_H_active_certificate.sobj'))
    start=time.perf_counter()
    if not p.verify(stored['coefficients'],stored['certificates']):
        raise ArithmeticError('saved source identity failed')
    report=dict(verification_seconds=time.perf_counter()-start,
                status='exact_local_symbolic_identity_verified',
                full_Hhat_certified=False,boundaries_certified=False,
                symbolic_parameters=list(map(str,p.K.ring().gens())))
    print(json.dumps(report),flush=True)
    if args.solve:
        ds=[p.R(c.denominator()) for c in stored['certificates']]
        nums=[p.R(c.numerator()) for c in stored['certificates']]
        degree=max(int(num.degree()) for num in nums)
        support=set()
        for num in nums:
            for e in num.dict():
                support.add(tuple(e) if isinstance(e,tuple) else (int(e),))
        def timeout(*_): raise TimeoutError('fixed solve time limit reached')
        signal.signal(signal.SIGALRM,timeout);signal.alarm(args.seconds)
        start=time.perf_counter()
        try:
            result=p.search_fixed(stored['coefficients'],degree,ds,support)
            report['fixed_solve_status']='bounded_ansatz_failed' if result is None else 'exact_identity_verified'
            if result is not None: report['matrix_shape']=list(result['matrix_shape'])
        except TimeoutError:
            report['fixed_solve_status']='timeout'
        finally:
            signal.alarm(0)
        report.update(fixed_solve_seconds=time.perf_counter()-start,
                      numerator_degree=degree,support_terms=len(support),
                      denominator_support_supplied_from_saved_certificate=True)
    path=ROOT/'out/holonomic_source/8_9_fixed_symbolic_profile.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)


if __name__=='__main__': main()
