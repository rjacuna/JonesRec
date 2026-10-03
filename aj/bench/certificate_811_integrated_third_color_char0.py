"""Bounded characteristic-zero color law of the actual coupled174 source.

Retain the original first color's new-k1 child, both finite k2 faces, and the
true new k2=n+1 term bound by the actual terminal12 diagonal color law.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix
from certificate_811_local import OUT
from certificate_811_integrated_second_source_char0 import GenericSourceChart


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--rows',type=int,default=4);args=ap.parse_args();start=time.perf_counter()
    first=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));lower=load(str(OUT/'actual_integrated_second_lower_relations.sobj'));terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'));fiber=load(str(OUT/'actual_integrated_third_color_n2.sobj'))
    chart=GenericSourceChart(first).build();K=chart.K;R=chart.R;L=chart.L;v=chart.v;N=chart.N;Z=chart.Z;count=min(args.rows,chart.B.nrows())
    def shiftN(f):return K(f.numerator()(v,v*N,Z))/f.denominator()(v,v*N,Z)
    def shiftNL(f):
        return L(R([shiftN(K(c)) for c in f.numerator().list()]))/R([shiftN(K(c)) for c in f.denominator().list()])
    Bnew=chart.B.apply_map(shiftNL);keep=list(range(40))+list(range(48,52))
    C44=first['reduced_transports'][3].matrix_from_rows_and_columns(keep,keep).apply_map(chart.embed).change_ring(L)
    def scalar(f):
        g=chart.embed(f)
        if g.numerator().degree()>0 or g.denominator().degree()>0:raise ArithmeticError('actual char0 color face still depends on k2')
        return K(g.numerator()[0])/g.denominator()[0]
    El=lower['physical44_embedding'].apply_map(scalar).change_ring(K);Eu=terminal['physical44_embedding'].apply_map(scalar).change_ring(K);Enew=Eu.apply_map(shiftN)
    Cl=lower['reduced_transports'][3].apply_map(scalar).change_ring(K);Cu=terminal['reduced_transports'][3].apply_map(scalar).change_ring(K)
    quotients=[];lowers=[];uppers=[];births=[];fluxes=[]
    for i in range(count):
        literal=Bnew.row(i)*C44
        reduced,flux=chart.reduce(literal,moving_points=[chart.p/chart.q],positive_points=[chart.q**2*N**2])
        lo=flux.apply_map(lambda f:chart.at(f,1))*El
        up=(flux.apply_map(chart.shift)*chart.M*Eu.change_ring(L)).apply_map(lambda f:chart.at(f,N**2))
        born=Bnew.row(i).apply_map(lambda f:chart.at(f,chart.q*N**2))*Enew*Cu
        quotients.append(reduced);lowers.append(-lo);uppers.append(up+born);births.append(born);fluxes.append(flux)
        if i%4==0:print(json.dumps(dict(phase='actual_char0_coupled_color_row',row=i,seconds=time.perf_counter()-start)),flush=True)
        save(dict(completed_rows=i+1,quotient130_rows=quotients,negative_lower32_rows=lowers,actual_upper12_rows=uppers,new_k2_terminal12_rows=births,original_second_axis_flux44_rows=fluxes,partial=True),str(OUT/'actual_integrated_third_color_char0_prefix.sobj'))
    Cq=matrix(K,quotients);Clo=matrix(K,lowers);Cup=matrix(K,uppers);Born=matrix(K,births)
    Kf=fiber['field'];F=Kf.ring().base_ring();zf=Kf(Kf.ring().gen());vf=F(4);Nf=vf**2
    def specialize(f):
        def pol(p):return sum((F(c)*vf**a*Nf**b*zf**d for (a,b,d),c in p.dict().items()),Kf(0))
        den=pol(f.denominator())
        if not den:raise ArithmeticError('char0 color original denominator vanishes on actualn2 fiber')
        return pol(f.numerator())/den
    for A,old in [(Cq,fiber['color_quotient130'].matrix_from_rows(list(range(count)))),(Clo,fiber['color_negative_lower32'].matrix_from_rows(list(range(count)))),(Cup,fiber['color_actual_upper12'].matrix_from_rows(list(range(count)))),(Born,fiber['color_new_k2_terminal12'].matrix_from_rows(list(range(count)))),(Cl,fiber['color_lower32']),(Cu,fiber['color_terminal12'])]:
        if A.apply_map(specialize).change_ring(Kf)!=old:raise ArithmeticError('char0 color coefficient differs from retained actualn2 law')
    matrices=[Cq,Clo,Cup,Born,Cl,Cu];denominators={f.denominator() for A in matrices for f in A.list() if f};factors=sorted({p for den in denominators for p,m in den.factor()},key=str)
    profiles={}
    for name,A in [('quotient130',Cq),('negative_lower32',Clo),('actual_upper12',Cup),('new_k2_terminal12',Born),('lower32',Cl),('terminal12',Cu)]:
        profiles[name]=dict(nonzero_entries=sum(bool(f) for f in A.list()),numerator_max_degrees=[max([-1]+[int(f.numerator().degree(g)) for f in A.list() if f]) for g in chart.P.gens()],denominator_max_degrees=[max([-1]+[int(f.denominator().degree(g)) for f in A.list() if f]) for g in chart.P.gens()],max_numerator_terms=max([0]+[len(f.numerator().dict()) for f in A.list() if f]),max_denominator_terms=max([0]+[len(f.denominator().dict()) for f in A.list() if f]))
    report=dict(status='actual_coupled174_color_source_char0_replayed',completed_rows=count,complete=count==130,source_dimensions=[130,32,12],exact_original44_rational_source_replays=count,exact_actualn2_fiber_coefficient_comparisons=count*186+32*32+12*12,variables=['v','N','X3'],profiles=profiles,added_transport_denominator_factors=list(map(str,factors)),original_new_k1_child_in_first_color44_retained=True,actual_new_k2_term_bound_by_diagonal_terminal12=True,both_original_lower_and_canonical_upper_faces_retained=True,source_scope='color n to n+1 for k3<=n; every original preproduct guard retained',characteristic_zero=True,kernel_source_binding_complete=False,natural_guard_proofs_complete=False,raw_target_reduction_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,color_quotient130=Cq,color_negative_lower32=Clo,color_actual_upper12=Cup,color_new_k2_terminal12=Born,color_lower32=Cl,color_terminal12=Cu,second_axis_flux44=matrix(L,fluxes),original_first_color44=C44,old_source_basis130=chart.B,new_source_basis130=Bnew,report=report)
    if count==130:
        C=matrix(K,174,174);C[:130,:130]=Cq;C[:130,130:162]=Clo;C[:130,162:]=Cup;C[130:162,130:162]=Cl;C[162:,162:]=Cu;artifact['coupled_color_transport174']=C
    stem='actual_integrated_third_color_char0'+('_rows'+str(count) if count<130 else '')
    save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
