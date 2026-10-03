"""Test the raw9 candidate at fresh symbolic-color specializations.

Exact QQ(v,N) source rows and GF(p)(N) physical readouts are inputs.
No finite-field result is promoted to a characteristic-zero or Lean proof.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,matrix,vector
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
DIMS={'zero':104,'frame':12,'linear':87,'constant_regular_terminal':12}


def source_bank():
    rows=[];inputs=[];labels=[]
    for kind,count in DIMS.items():
        shards=[]
        for path in OUT.glob('actual_raw9_symbolic_source_'+kind+'_*_char0.sobj'):
            d=load(str(path));r=d['report'];shards.append((r['start'],path,d))
        expected=0
        for start,path,d in sorted(shards):
            if start!=expected:raise ArithmeticError('incomplete or overlapping source shards: '+kind)
            inputs.append(origin(path));rows.extend(d['rows'].rows())
            labels.extend(dict(kind=kind,index=start+j) for j in range(d['rows'].nrows()))
            expected+=d['rows'].nrows()
        if expected!=count:raise ArithmeticError('incomplete source family: '+kind)
    for name in ['actual_raw9_symbolic_born_source_rows_char0','actual_raw9_symbolic_terminal_five_source_rows_char0']:
        path=OUT/(name+'.sobj');d=load(str(path));inputs.append(origin(path));rows.extend(d['rows'].rows())
        labels.extend(dict(kind=name,index=j) for j in range(d['rows'].nrows()))
    return rows,inputs,labels


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--N',type=int,nargs='+',default=[16,17,19])
    args=ap.parse_args();started=time.perf_counter();fp=GF(1000003);v=fp(4)
    sources,inputs,labels=source_bank();physical=[]
    for offset in range(1,23):
        p=OUT/('actual_raw9_physical_pullback_symbolic_N_v4'+('' if offset==1 else '_offset'+str(offset))+'.sobj')
        physical.append(load(str(p))['row']);inputs.append(origin(p))
    rawpath=ROOT/'out/qholo/8_11_ahat.json'
    if origin(rawpath)['sha256']!=RAW_SHA:raise ArithmeticError('raw target changed')
    raw=json.loads(rawpath.read_text())['coefficients'];qe={e:v**(-2*e) for _,_,e,_ in raw}
    grouped=[{} for _ in range(14)]
    for r,j,e,c in raw:grouped[r][j]=grouped[r].get(j,fp(0))+fp(c)*qe[e]
    reports=[];certificates=[]
    for nvalue in args.N:
        N=fp(nvalue)
        def source_sample(f):
            den=f.denominator().change_ring(fp)(v,N)
            if not den:raise ArithmeticError('source specialization guard failed')
            return fp(f.numerator().change_ring(fp)(v,N))/den
        def physical_sample(f):
            den=f.denominator()(N)
            if not den:raise ArithmeticError('physical specialization guard failed')
            return fp(f.numerator()(N))/den
        W=[vector(fp,1319)]+[row.apply_map(physical_sample).change_ring(fp) for row in physical];W[0][0]=1
        H=matrix(fp,[[source_sample(f) for f in row] for row in sources]);ids=list(H.transpose().pivots());B=H.matrix_from_rows(ids)
        cols=list(B.pivots());inv=B.matrix_from_columns(cols).inverse()
        targets=[]
        for i in range(10):
            color=v**i*N;powers={j:color**(-2*j) for group in grouped for j in group}
            weights=[sum((c*powers[j] for j,c in group.items()),fp(0)) for group in grouped]
            targets.append(sum((a*W[i+r] for r,a in enumerate(weights)),vector(fp,1319)))
        U=matrix(fp,targets);weights=U.matrix_from_columns(cols)*inv;P=U-weights*B
        rank9=int(P[:9].rank());rank10=int(P.rank());entry=dict(N=nvalue,source_rows=int(H.nrows()),source_rank=int(B.nrows()),first_nine_rank=rank9,first_ten_rank=rank10)
        if rank9==9 and rank10==9:
            piv=list(P[:9].pivots());a=vector(fp,[P[9,j] for j in piv])*P[:9].matrix_from_columns(piv).inverse()
            ell=weights.row(9)-a*weights[:9]
            if U.row(9)!=a*U[:9]+ell*B:raise ArithmeticError('all-coordinate raw closure replay failed')
            entry['raw_identity_coordinate_checks']=1319;certificates.append(dict(N=nvalue,target_weights=a,source_weights=ell,source_selectors=ids))
        reports.append(entry);print(json.dumps(dict(stage='closure_probe_passed',**entry,seconds=time.perf_counter()-started)),flush=True)
    report=dict(status='raw9_fresh_color_specialization_probe',specializations=reports,raw_operator_sha256=RAW_SHA,
        characteristic_zero=False,symbolic_N_closure_proved=False,kernel_lean_checked=False,inputs=inputs,seconds=time.perf_counter()-started)
    stem='actual_raw9_fresh_color_closure_probe_'+'_'.join(map(str,args.N))
    atomic_save(OUT/(stem+'.sobj'),dict(certificates=certificates,source_labels=labels,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
