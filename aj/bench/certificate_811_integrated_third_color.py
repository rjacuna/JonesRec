"""Actual color law for quotient130, lower32, and terminal12, with new k2 term.

The original first-integrated source color already contains its new-k1 child.
After the actual k2 sum, the sole new term k2=n+1 is bound through the genuine
terminal12 diagonal color law. Both contracted finite faces are retained.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_integrated_second_source_chart import SourceChart


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=2);ap.add_argument('--rows',type=int,default=4);args=ap.parse_args();start=time.perf_counter()
    first=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));original=load(str(OUT/'actual_integrated_first_affine56.sobj'))
    lower=load(str(OUT/'actual_integrated_second_lower_relations.sobj'));terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'))
    old=SourceChart(first,n=args.n).build();newdata=load(str(OUT/('actual_integrated_second_source_chart_n'+str(args.n+1)+'.sobj')))
    new=SourceChart(first,n=args.n+1);Bnew=newdata['retained_basis'];B=old.B;L=old.L;K=old.K;F=old.F;count=min(args.rows,Bnew.nrows())
    if Bnew.nrows()!=130 or B.nrows()!=130:raise ArithmeticError('actual color source changed residual dimension')
    def scalar(chart,f):
        g=chart.embed(f)
        if g.numerator().degree()>0 or g.denominator().degree()>0:raise ArithmeticError('actual color face coefficient still depends on k2')
        return chart.K(g.numerator()[0])/g.denominator()[0]
    El=lower['physical44_embedding'].apply_map(lambda f:scalar(old,f)).change_ring(K)
    Eu=terminal['physical44_embedding'].apply_map(lambda f:scalar(old,f)).change_ring(K)
    Eunext=terminal['physical44_embedding'].apply_map(lambda f:scalar(new,f)).change_ring(K)
    Cl=lower['reduced_transports'][3].apply_map(lambda f:scalar(old,f)).change_ring(K)
    Cu=terminal['reduced_transports'][3].apply_map(lambda f:scalar(old,f)).change_ring(K)
    C44=old.original_transports[3]
    row_records=[];quotients=[];lowers=[];uppers=[];fluxes=[];births=[]
    for i in range(count):
        literal=Bnew.row(i)*C44
        
        try:reduced,flux=old.reduce(literal,moving_points=[old.p/old.q],positive_points=[old.q**2*old.N**2])
        except ArithmeticError:
            save(dict(row=i,literal=literal,source_chart=old.artifact()),str(OUT/'actual_integrated_third_color_failed_row_n2.sobj'))
            print(json.dumps(dict(phase='actual_third_color_retained_unreduced_row',row=i)),flush=True)
            raise
        lo=flux.apply_map(lambda f:old.at(f,1))*El
        transported=flux.apply_map(old.shift)*old.M
        up=(transported*Eu.change_ring(L)).apply_map(lambda f:old.at(f,old.N**2))
        # This is the actual new k2=n+1 term of the new finite sum, using
        # new-color terminal first source and its old-terminal diagonal law.
        born=Bnew.row(i).apply_map(lambda f:old.at(f,new.N**2))*Eunext*Cu
        quotients.append(reduced);lowers.append(-lo);uppers.append(up+born);fluxes.append(flux);births.append(born)
        row_records.append(dict(basis_index=i,literal_old_box_source44=literal,second_axis_flux44=flux,
                                quotient130_row=reduced,negative_lower32_row=-lo,
                                canonical_old_terminal12_row=up,actual_new_k2_terminal12_row=born,
                                actual_upper_row=up+born))
        if i%8==0:print(json.dumps(dict(phase='actual_third_color_source_row',row=i,seconds=time.perf_counter()-start)),flush=True)
    Cq=matrix(K,quotients);Clo=matrix(K,lowers);Cup=matrix(K,uppers);newterms=matrix(K,births)
    states=old.actual_states(original);nextstates=newdata['actual_quotient_states']
    originalstates={(r['n'],r['k2'],r['k3']):vector(F,list(r['state'][:40])+list(r['state'][52:56])) for r in original['actual_source_states']}
    checks=0;childchecks=0;facechecks=0;actualold=[];actualnew=[]
    def atZ(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('actual coupled color source lattice guard fails')
        return F(f.numerator()(z))/den
    for k3 in range(args.n+1):
        z=old.v**(2*k3);ss=states[k3]
        low=vector(F,[originalstates[args.n,0,k3][i] for i in lower['retained_indices']])
        upper=vector(F,[originalstates[args.n,args.n,k3][i] for i in terminal['retained_indices']])
        lownew=vector(F,[originalstates[args.n+1,0,k3][i] for i in lower['retained_indices']])
        upnew=vector(F,[originalstates[args.n+1,args.n+1,k3][i] for i in terminal['retained_indices']])
        expected=nextstates[k3][:count]
        predicted=Cq.apply_map(lambda f:atZ(f,z)).change_ring(F)*ss+Clo.apply_map(lambda f:atZ(f,z)).change_ring(F)*low+Cup.apply_map(lambda f:atZ(f,z)).change_ring(F)*upper
        if predicted!=expected:raise ArithmeticError(('actual quotient color law and two-face ledger fails',k3))
        if Cl.apply_map(lambda f:atZ(f,z)).change_ring(F)*low!=lownew or Cu.apply_map(lambda f:atZ(f,z)).change_ring(F)*upper!=upnew:
            raise ArithmeticError('actual reduced face color law fails')
        # Independent source readback at the one true new k2 term.
        literal_newterm=Bnew.matrix_from_rows(list(range(count))).apply_map(lambda f:atZ(old.at(f,new.N**2),z)).change_ring(F)*originalstates[args.n+1,args.n+1,k3]
        bridged_newterm=newterms.apply_map(lambda f:atZ(f,z)).change_ring(F)*upper
        if literal_newterm!=bridged_newterm:raise ArithmeticError('actual new k2 term differs from genuine terminal diagonal law')
        checks+=count;childchecks+=count;facechecks+=44
        actualold.append(dict(k3=k3,state174=vector(F,list(ss)+list(low)+list(upper))))
        actualnew.append(dict(k3=k3,state174=vector(F,list(nextstates[k3])+list(lownew)+list(upnew))))
    artifact=dict(field=K,color_quotient130=Cq,color_negative_lower32=Clo,color_actual_upper12=Cup,
                  color_new_k2_terminal12=newterms,color_lower32=Cl,color_terminal12=Cu,
                  second_axis_flux44=matrix(L,fluxes),records=row_records,actual_old_states=actualold,actual_new_states=actualnew,
                  original_first_source_color44=C44,old_source_basis=B,new_source_basis=Bnew,
                  all_original_face_preproduct_guards_retained=True)
    if count==130:
        C=matrix(K,174,174);C[:130,:130]=Cq;C[:130,130:162]=Clo;C[:130,162:]=Cup
        C[130:162,130:162]=Cl;C[162:,162:]=Cu;artifact['coupled_color_transport174']=C
    report=dict(status='actual_coupled_second_integrated_color_source_replayed',n=args.n,next_n=args.n+1,v=int(old.v),N=int(old.N),prime=int(F.characteristic()),completed_rows=count,complete=count==130,source_dimensions=[130,32,12],exact_original44_rational_source_replays=count,actual_finite_color_source_coordinate_checks=checks,actual_new_k2_terminal_coordinate_checks=childchecks,actual_lower_and_diagonal_terminal_checks=facechecks,new_k2_creation_source='new k2=n+1 term uses terminal12 diagonal color law; no independent birth source',original_new_k1_creation_carried_in_first_color44=True,all_original_lower_and_canonical_upper_faces_retained=True,actual_source_scope='color n to n+1 for every k3<=n',characteristic_zero=False,kernel_source_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact['report']=report;stem='actual_integrated_third_color_n'+str(args.n)+('_rows'+str(count) if count<130 else '')
    save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
