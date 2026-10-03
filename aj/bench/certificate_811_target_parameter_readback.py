"""Read back symbolic physical rows at the frozen original color transition."""
import argparse,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,vector
from certificate_811_integrated_augmented_source_relations import origin
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--through',type=int,default=2)
    args=ap.parse_args();fp=GF(1000003);phi=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))['color1319'];checks=[]
    def path(d):return OUT/('actual_raw9_physical_pullback_symbolic_N_v4'+('' if d==1 else '_offset'+str(d))+'.sobj')
    def at(row,N):
        def scalar(f):
            den=f.denominator()(fp(N))
            if not den:raise ArithmeticError('symbolic physical row guard fails')
            return fp(f.numerator()(fp(N)))/den
        return row.apply_map(scalar).change_ring(fp)
    for d in range(1,args.through+1):
        source=path(d);row=load(str(source))['row']
        incoming=vector(fp,1319)
        if d==1:incoming[0]=1
        else:incoming=at(load(str(path(d-1)))['row'],64)
        predicted=incoming*phi;actual=at(row,16)
        if actual!=predicted:raise ArithmeticError('symbolic physical composition readback failed')
        mutated=vector(fp,actual);mutated[0]+=1
        if mutated==predicted:raise ArithmeticError('row mutation accepted')
        checks.append(dict(offset=d,input=origin(source),coordinate_checks=1319,mutation_rejected=True))
    report=dict(status='symbolic_N_physical_rows_composition_readback',field=dict(prime=1000003,v=4,n=2),
        checks=checks,characteristic_zero=False,generic_target_closure_proved=False,ann_all_proved=False)
    destination=OUT/('actual_raw9_physical_rows_symbolic_N_readback_through'+str(args.through)+'.json')
    destination.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
