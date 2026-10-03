"""Third-index transport of the actual coupled174 source at a chosen color.

No raw target is invented. Every summed44 source law retains its original
second-axis flux, negative lower32, and actual terminal12 contraction.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_integrated_second_source_chart import SourceChart


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=3);ap.add_argument('--rows',type=int,default=130);args=ap.parse_args();start=time.perf_counter()
    first=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));original=load(str(OUT/'actual_integrated_first_affine56.sobj'))
    lower=load(str(OUT/'actual_integrated_second_lower_relations.sobj'));terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'))
    chart=SourceChart(first,n=args.n).build();K=chart.K;L=chart.L;F=chart.F;R=chart.R;Z=chart.Z;q=chart.q;B=chart.B;count=min(args.rows,B.nrows())
    def scalar(f):
        g=chart.embed(f)
        if g.numerator().degree()>0 or g.denominator().degree()>0:raise ArithmeticError('source-only third face has k2 dependence')
        return K(g.numerator()[0])/g.denominator()[0]
    El=lower['physical44_embedding'].apply_map(scalar).change_ring(K);Eu=terminal['physical44_embedding'].apply_map(scalar).change_ring(K)
    Tl=lower['reduced_transports'][2].apply_map(scalar).change_ring(K);Tu=terminal['reduced_transports'][2].apply_map(scalar).change_ring(K)
    def shiftZ(f):
        def pol(a):return R([K(c.numerator()(q*Z))/c.denominator()(q*Z) for c in a.list()])
        return L(pol(f.numerator()))/pol(f.denominator())
    rows=[];fluxes=[];lowers=[];uppers=[]
    for i in range(count):
        literal=B.row(i).apply_map(shiftZ)*chart.original_transports[2]
        reduced,flux=chart.reduce(literal);lo=flux.apply_map(lambda f:chart.at(f,1))*El
        up=(flux.apply_map(chart.shift)*chart.M*Eu.change_ring(L)).apply_map(lambda f:chart.at(f,chart.N**2))
        rows.append(reduced);fluxes.append(flux);lowers.append(-lo);uppers.append(up)
        if i%8==0:print(json.dumps(dict(phase='actual_third_source_only_row',n=args.n,row=i,seconds=time.perf_counter()-start)),flush=True)
    T=matrix(K,rows);Lo=matrix(K,lowers);Up=matrix(K,uppers);actual=[];states=chart.actual_states(original)
    originalstates={(r['n'],r['k2'],r['k3']):vector(F,list(r['state'][:40])+list(r['state'][52:56])) for r in original['actual_source_states']}
    def atZ(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('actual third source-only lattice guard fails')
        return F(f.numerator()(z))/den
    for k3 in range(args.n+1):
        low=vector(F,[originalstates[args.n,0,k3][j] for j in lower['retained_indices']])
        upper=vector(F,[originalstates[args.n,args.n,k3][j] for j in terminal['retained_indices']])
        actual.append(dict(k3=k3,state174=vector(F,list(states[k3])+list(low)+list(upper))))
    checks=0
    for old,new in zip(actual,actual[1:]):
        z=chart.v**(2*old['k3']);ss=old['state174'];expected=new['state174'][:count]
        predicted=T.apply_map(lambda f:atZ(f,z)).change_ring(F)*ss[:130]+Lo.apply_map(lambda f:atZ(f,z)).change_ring(F)*ss[130:162]+Up.apply_map(lambda f:atZ(f,z)).change_ring(F)*ss[162:]
        if predicted!=expected:raise ArithmeticError('actual third source-only finite two-face ledger fails')
        if Tl.apply_map(lambda f:atZ(f,z)).change_ring(F)*ss[130:162]!=new['state174'][130:162] or Tu.apply_map(lambda f:atZ(f,z)).change_ring(F)*ss[162:]!=new['state174'][162:]:
            raise ArithmeticError('actual third source-only face law fails')
        checks+=count
    report=dict(status='actual_coupled174_source_only_third_transport_replayed',n=args.n,v=int(chart.v),N=int(chart.N),prime=int(F.characteristic()),completed_rows=count,complete=count==130,exact_original44_rational_source_replays=count,actual_finite_source_coordinate_checks=checks,original_lower_and_actual_terminal_faces_retained=True,no_raw_target_placeholder=True,scope='third index k3<n with both actual finite k2 faces',characteristic_zero=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,quotient130_transport=T,negative_lower32_coupling=Lo,positive_terminal12_coupling=Up,lower32_transport=Tl,terminal12_transport=Tu,second_axis_flux44=matrix(L,fluxes),actual_states=actual,report=report)
    if count==130:
        M=matrix(K,174,174);M[:130,:130]=T;M[:130,130:162]=Lo;M[:130,162:]=Up;M[130:162,130:162]=Tl;M[162:,162:]=Tu
        artifact['coupled_third_transport174']=M
    stem='actual_integrated_third_source_only_n'+str(args.n)+('_rows'+str(count) if count<130 else '')
    save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
