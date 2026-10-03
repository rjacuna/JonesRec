"""Bounded characteristic-zero third source174 with both actual k2 faces.

Every row is an exact identity of the original integrated44 source. The
QQ(v,N,X3) laws are compared literally with the retained actualn2 fiber.
No source independence or separate quotient-target zero is introduced.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix
from certificate_811_local import OUT
from certificate_811_integrated_second_source_char0 import GenericSourceChart


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--rows',type=int,default=4);args=ap.parse_args();start=time.perf_counter()
    first=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));lower=load(str(OUT/'actual_integrated_second_lower_relations.sobj'));terminal=load(str(OUT/'actual_integrated_terminal_constraint.sobj'))
    original=load(str(OUT/'actual_integrated_third_coupled_n2.sobj'));chart=GenericSourceChart(first).build();K=chart.K;R=chart.R;L=chart.L;B=chart.B;v=chart.v;N=chart.N;Z=chart.Z;q=chart.q;count=min(args.rows,B.nrows())
    keep=list(range(40))+list(range(48,52));M3=first['reduced_transports'][2].matrix_from_rows_and_columns(keep,keep).apply_map(chart.embed).change_ring(L)
    def scalar(f):
        g=chart.embed(f)
        if g.numerator().degree()>0 or g.denominator().degree()>0:raise ArithmeticError('char0 actual face source still depends on k2')
        return K(g.numerator()[0])/g.denominator()[0]
    El=lower['physical44_embedding'].apply_map(scalar).change_ring(K);Eu=terminal['physical44_embedding'].apply_map(scalar).change_ring(K)
    Tl=lower['reduced_transports'][2].apply_map(scalar).change_ring(K);Tu=terminal['reduced_transports'][2].apply_map(scalar).change_ring(K)
    def shiftZ(f):
        def pol(p):return R([K(c.numerator()(v,N,q*Z))/c.denominator()(v,N,q*Z) for c in p.list()])
        return L(pol(f.numerator()))/pol(f.denominator())
    rows=[];fluxes=[];lowers=[];uppers=[]
    for i in range(count):
        literal=B.row(i).apply_map(shiftZ)*M3;reduced,flux=chart.reduce(literal)
        lo=flux.apply_map(lambda f:chart.at(f,1))*El
        up=(flux.apply_map(chart.shift)*chart.M*Eu.change_ring(L)).apply_map(lambda f:chart.at(f,N**2))
        rows.append(reduced);fluxes.append(flux);lowers.append(-lo);uppers.append(up)
        if i%4==0:print(json.dumps(dict(phase='actual_third_char0_source_row',row=i,seconds=time.perf_counter()-start)),flush=True)
        save(dict(completed_rows=i+1,quotient130_rows=rows,negative_lower32_rows=lowers,positive_terminal12_rows=uppers,second_axis_flux44_rows=fluxes,partial=True),str(OUT/'actual_integrated_third_source_char0_prefix.sobj'))
    T=matrix(K,rows);Lo=matrix(K,lowers);Up=matrix(K,uppers);Fl=matrix(L,fluxes)
    Kf=original['field'];F=Kf.ring().base_ring();zf=Kf(Kf.ring().gen());vf=F(4);Nf=vf**2
    def specialize(f):
        def pol(p):return sum((F(c)*vf**a*Nf**b*zf**d for (a,b,d),c in p.dict().items()),Kf(0))
        den=pol(f.denominator())
        if not den:raise ArithmeticError('char0 source original denominator vanishes at actualn2 fiber')
        return pol(f.numerator())/den
    for A,old in [(T,original['third_quotient130_transport'].matrix_from_rows(list(range(count)))),(Lo,original['negative_lower32_coupling'].matrix_from_rows(list(range(count)))),(Up,original['positive_terminal12_coupling'].matrix_from_rows(list(range(count)))),(Tl,original['lower32_transport']),(Tu,original['terminal12_transport'])]:
        if A.apply_map(specialize).change_ring(Kf)!=old:raise ArithmeticError('char0 source coefficient differs from retained actualn2 source law')
    denominators={f.denominator() for A in [T,Lo,Up,Tl,Tu] for f in A.list() if f}
    factors=sorted({p for den in denominators for p,m in den.factor()},key=str)
    profiles={}
    for name,A in [('quotient130',T),('negative_lower32',Lo),('positive_terminal12',Up),('lower32',Tl),('terminal12',Tu)]:
        profiles[name]=dict(nonzero_entries=sum(bool(f) for f in A.list()),numerator_max_degrees=[max([-1]+[int(f.numerator().degree(g)) for f in A.list() if f]) for g in chart.P.gens()],denominator_max_degrees=[max([-1]+[int(f.denominator().degree(g)) for f in A.list() if f]) for g in chart.P.gens()],max_numerator_terms=max([0]+[len(f.numerator().dict()) for f in A.list() if f]),max_denominator_terms=max([0]+[len(f.denominator().dict()) for f in A.list() if f]))
    report=dict(status='actual_third_coupled_source_char0_replayed',completed_rows=count,complete=count==130,source_dimensions=[130,32,12],exact_original44_rational_source_replays=count,exact_actualn2_fiber_coefficient_comparisons=count*174+32*32+12*12,variables=['v','N','X3'],profiles=profiles,added_transport_denominator_factors=list(map(str,factors)),both_original_finite_k2_faces_retained=True,canonical_terminal_product_contracted_before_evaluation=True,source_scope='third shift for k3<n; original source and all preproduct guards retained',characteristic_zero=True,kernel_source_binding_complete=False,natural_guard_proofs_complete=False,raw_target_reduction_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,original_second44_connection=chart.M,original_third44_connection=M3,second_quotient_basis=B,third_quotient130_transport=T,negative_lower32_coupling=Lo,positive_terminal12_coupling=Up,lower32_transport=Tl,terminal12_transport=Tu,second_axis_flux44=Fl,report=report)
    if count==130:
        C=matrix(K,174,174);C[:130,:130]=T;C[:130,130:162]=Lo;C[:130,162:]=Up;C[130:162,130:162]=Tl;C[162:,162:]=Tu;artifact['coupled_third_transport174']=C
    stem='actual_integrated_third_source_char0'+('_rows'+str(count) if count<130 else '')
    save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
