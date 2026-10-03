"""Assemble an unchanged raw Ahat row over GF(1000003)(N).

Selected physical readouts keep every flux and face in their input shards.
This rational-function diagnostic does not certify characteristic zero.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--offset',type=int,required=True)
    args=ap.parse_args();i=args.offset;started=time.perf_counter()
    if not 0<=i<=9:raise ValueError('target offset must be0..9')
    rawpath=ROOT/'out/qholo/8_11_ahat.json'
    if origin(rawpath)['sha256']!=RAW_SHA:raise ArithmeticError('unchanged raw operator fingerprint failed')
    fp=GF(1000003);P=PolynomialRing(fp,'N');F=P.fraction_field();N=F(P.gen());v=fp(4)
    literal=json.loads(rawpath.read_text())['coefficients'];qe={e:v**(-2*e) for _,_,e,_ in literal}
    grouped=[{} for _ in range(14)]
    for d,j,e,c in literal:grouped[d][j]=grouped[d].get(j,fp(0))+fp(c)*qe[e]
    weights=[sum((F(c)*(v**i*N)**(-2*j) for j,c in group.items()),F(0)) for group in grouped]
    row=vector(F,1319);inputs=[]
    for d,w in enumerate(weights):
        offset=d+i
        if offset==0:
            row[0]+=w;continue
        path=OUT/('actual_raw9_physical_pullback_symbolic_N_v4'+('' if offset==1 else '_offset'+str(offset))+'.sobj')
        data=load(str(path));inputs.append(origin(path));row+=w*data['row']
        print(json.dumps(dict(stage='raw_readout_added',target_offset=i,physical_offset=offset,seconds=time.perf_counter()-started)),flush=True)
    def sample(f):return fp(f.numerator()(16))/f.denominator()(16)
    oldpath=OUT/'actual_integrated_raw_target_extra8_n2_at_2.sobj'
    old=load(str(oldpath))['unchanged_raw_target_rows16'].row(i)
    if row.apply_map(sample).change_ring(fp)!=old:raise ArithmeticError('symbolic raw row differs from original raw target')
    report=dict(status='unchanged_raw_target_symbolic_N_row',field='GF(1000003)(N)',v=4,offset=i,
        raw_operator_sha256=RAW_SHA,literal_raw_rows=len(literal),original_fiber_coordinate_checks=1319,
        raw_content_divided=False,characteristic_zero=False,generic_target_closure_proved=False,
        inputs=inputs+[origin(oldpath)],seconds=time.perf_counter()-started)
    stem='actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)
    atomic_save(OUT/(stem+'.sobj'),dict(row=row,raw_weights14=vector(F,weights),report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
