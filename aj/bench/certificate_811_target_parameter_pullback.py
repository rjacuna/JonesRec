"""Selected physical pullbacks with a symbolic color parameter.

A finite-field rational function in N is diagnostic for characteristic-zero
reconstruction. Save original flux recipes and verify specialization against
the frozen original transition. No target annihilation is assumed.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,vector
from certificate_811_integrated_augmented_pullback import OriginalData,ActualFiber
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--legacy-check',action='store_true')
    ap.add_argument('--step',type=int,default=1)
    args=ap.parse_args();started=time.perf_counter();fp=GF(1000003)
    if not 1<=args.step<=22:raise ValueError('physical offset must be1..22')
    data=OriginalData() if args.legacy_check or args.step==1 else None
    old=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))
    if args.legacy_check:
        fiber=ActualFiber(data,2);seed=vector(fp,1319);seed[0]=1
        row,recipe=fiber.pullback(seed)
        if row!=old['color1319'].row(0):raise ArithmeticError('default constructor changed original transition')
        print(json.dumps(dict(status='legacy_parameter_constructor_passed',coordinate_checks=1319,seconds=time.perf_counter()-started)),flush=True)
        return
    P=PolynomialRing(fp,'N');F=P.fraction_field();N=F(P.gen())
    cachepath=OUT/'actual_raw9_parameter_fiber_symbolic_N_v4.sobj'
    if cachepath.exists():
        cached=load(str(cachepath));fiber=ActualFiber.__new__(ActualFiber)
        fiber.__dict__.update(cached['fiber_fields'])
        from certificate_811_integrated_augmented_pullback import BornFiber
        fiber.born=BornFiber.__new__(BornFiber);fiber.born.__dict__.update(cached['born_fields']);fiber.born.o=fiber
        fingerprints=cached['original_source_artifacts']
    else:
        if data is None:data=OriginalData()
        fiber=ActualFiber(data,2,coefficient_field=F,parameter_N=N)
        fingerprints=data.fingerprints
        atomic_save(cachepath,dict(fiber_fields={k:v for k,v in fiber.__dict__.items() if k not in ['data','born']},
                                  born_fields={k:v for k,v in fiber.born.__dict__.items() if k!='o'},
                                  original_source_artifacts=fingerprints))
    print(json.dumps(dict(stage='symbolic_color_chart_ready',physical_offset=args.step,seconds=time.perf_counter()-started)),flush=True)
    if args.step==1:
        seed=vector(F,1319);seed[0]=1
    else:
        previouspath=OUT/('actual_raw9_physical_pullback_symbolic_N_v4'+('' if args.step==2 else '_offset'+str(args.step-1))+'.sobj')
        previous=load(str(previouspath));shift=lambda f:F(f.numerator()(4*N))/f.denominator()(4*N)
        seed=previous['row'].apply_map(shift).change_ring(F)
    row,recipe=fiber.pullback(seed)
    def at(f):
        den=f.denominator()(fp(16))
        if not den:raise ArithmeticError('symbolic pullback denominator singular at retained color')
        return fp(f.numerator()(fp(16)))/den
    expected=old['color1319'].row(0) if args.step==1 else seed.apply_map(at).change_ring(fp)*old['color1319']
    if row.apply_map(at).change_ring(fp)!=expected:
        raise ArithmeticError('symbolic physical pullback differs from original transition')
    report=dict(status='symbolic_N_physical_pullback',field='GF(1000003)(N)',v=4,
        nonzero=sum(bool(f) for f in row),original_fiber_coordinate_checks=1319,
        physical_offset=args.step,original_flux_recipes_retained=True,characteristic_zero=False,
        generic_target_closure_proved=False,ann_all_proved=False,inputs=fingerprints,
        seconds=time.perf_counter()-started)
    stem='actual_raw9_physical_pullback_symbolic_N_v4'+('' if args.step==1 else '_offset'+str(args.step))
    atomic_save(OUT/(stem+'.sobj'),dict(row=row,recipe=recipe,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
