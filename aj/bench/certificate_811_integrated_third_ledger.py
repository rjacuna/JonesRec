"""Assemble actual n2 third-axis target using genuine born/terminal bridges.

The174 source lives on the old k3 box. The born3 source11 lives on its old
k2 box; the born23 row is an actual endpoint of that second box. All signs,
raw weights and disjoint shell terms are retained. This lattice diagnostic
does not assert a characteristic-zero flux or all-index annihilation.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();coupled=load(str(OUT/'actual_integrated_third_coupled_n2.sobj'))
    births=load(str(OUT/'actual_integrated_birth_strata.sobj'))
    b2=load(str(OUT/'actual_integrated_birth_target_lattice_n2_2.sobj'))['strata'][0]
    b3=load(str(OUT/'actual_integrated_birth_target_lattice_n2_3.sobj'))['strata'][0]
    b23=load(str(OUT/'actual_integrated_birth_target_lattice_n2_23.sobj'))['strata'][0]
    bridge=load(str(OUT/'actual_integrated_birth_terminal_bridge.sobj'))
    F=GF(1000003);v=F(4);n=2;N=v**n
    def ev(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('actual third target original rational guard fails')
        return F(f.numerator()(z))/den
    def char0(f,k3=0):
        xs=[v,N,F(1),v**(2*k3)]; den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('actual birth-terminal bridge guard fails')
        return F(f.numerator().change_ring(F)(*xs))/den
    def bridge_row(shell,original_affine_indices):
        # Primitive elimination changes coefficients of retained coordinates,
        # including its lower and child terms. Select the reduced target row
        # by actual retained coordinate, never the pre-elimination affine row.
        positions={old:i for i,old in enumerate(shell['retained_indices'])}
        return vector(F,[shell['reduced_target'][positions[i]] for i in original_affine_indices])
    k3rows=[];oldsum=F(0);born2sum=F(0);firstbox=F(0)
    for state in coupled['actual_source_states']:
        k3=state['k3'];z=v**(2*k3)
        original=vector(F,[ev(f,z) for f in list(coupled['target_quotient130'])+
                           list(coupled['target_negative_lower32'])+list(coupled['target_positive_terminal12'])])
        ss=vector(F,list(state['quotient130'])+list(state['lower32'])+list(state['terminal12']))
        shell=next(r for r in b2['target_rows'] if r['indices'][2]==k3)
        row12=bridge_row(shell,bridge['born2_selected_affine_indices'])
        add=row12*bridge['born2_to_terminal12'].apply_map(lambda f:char0(f,k3)).change_ring(F)
        assembled=vector(F,list(original));assembled[162:]=assembled[162:]+add
        old=original.dot_product(ss); born=add.dot_product(state['terminal12']);total=assembled.dot_product(ss)
        if born!=F(shell['report']['actual_target']) or total!=old+born:
            raise ArithmeticError(('actual k3-box/born2 target row assembly mismatch',k3,
                                   int(born),shell['report']['actual_target'],int(total),int(old+born),
                                   shell['retained_indices'],
                                   [i for i,f in enumerate(shell['reduced_target']) if f]))
        oldsum+=old;born2sum+=born;firstbox+=total
        k3rows.append(dict(k3=k3,target174=assembled,actual_source174=ss,
                           old_box_target=int(old),born2_target=int(born),assembled_target=int(total)))
    stratum3=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    rows3=[];born3sum=F(0)
    for shell in b3['target_rows']:
        k2=shell['indices'][1]
        state=vector(F,[shell['actual_source'][i] for i in bridge['born3_selected_affine_indices']])
        target=shell['readout_target'];value=target.dot_product(state)
        if value!=F(shell['report']['actual_target']):raise ArithmeticError('actual born3 source11 target mismatch')
        born3sum+=value;rows3.append(dict(k2=k2,target11=target,actual_source11=state,target=int(value)))
    shell23=b23['target_rows'][0]
    row6=bridge_row(shell23,bridge['born23_selected_affine_indices'])
    endpoint=row6*bridge['born23_to_born3_terminal11'].apply_map(lambda f:char0(f)).change_ring(F)
    terminal=next(r for r in rows3 if r['k2']==n)['actual_source11'];born23=endpoint.dot_product(terminal)
    if born23!=F(shell23['report']['actual_target']):raise ArithmeticError('actual born23/born3 terminal target mismatch')
    secondbox=born3sum+born23; total=firstbox+secondbox
    if total:raise ArithmeticError('actual full raw third-axis target ledger is nonzero')
    report=dict(status='actual_full_third_target_two_boxes_and_endpoint_replayed',n=n,v=int(v),N=int(N),prime=int(F.characteristic()),
                old_k3_box_source_dimension=174,born3_k2_box_source_dimension=11,
                raw_old_box_target=int(oldsum),actual_born2_target=int(born2sum),
                augmented_k3_box_target=int(firstbox),actual_born3_target=int(born3sum),
                actual_born23_endpoint_target=int(born23),augmented_born3_k2_box_target=int(secondbox),
                assembled_raw_target=int(total),raw_operator_rows=457100,
                signs_and_disjoint_shells_retained=True,
                domains='source174:0<=k3<=n; source11 born{k3}:0<=k2<=n; born23 is its actual k2=n endpoint row',
                no_free_volume_padding_or_source_independence=True,
                characteristic_zero_certificate=False,kernel_source_binding_complete=False,
                final_third_flux_and_faces_open=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(k3_box_rows=k3rows,born3_k2_box_rows=rows3,born23_terminal11_row=endpoint,
              report=report),str(OUT/'actual_integrated_third_target_ledger_n2.sobj'))
    (OUT/'actual_integrated_third_target_ledger_n2.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
