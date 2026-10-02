"""Exact original-coordinate3 last-leaf tensor split after quotienting.

Keep the original0/1/2/3 rows and explicit quotient corrections. The
32-coordinate chart is a rational quotient, not the full16 tensor state.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,block_matrix
from certificate_811_local import OUT

def main():
    start=time.perf_counter();cut=load(str(OUT/'component3_cut_quotient.sobj'));old=load(str(OUT/'component2_cut_quotient.sobj'))
    chart=load(str(OUT/'component2_corrected_chart.sobj'));K=cut['field'];v,N,X,Y=map(K,K.ring().gens())
    d11=v**2*(Y-v**2*N**2)*(Y-1/(v**4*N**2));d01=-v**8*N**4*Y*(Y-v**2*N**2)/(v**6*N**4-1)
    permutation=[0,1,4,5,2,3,6,7];proofs=[]
    for axis in range(2):
        A=old['blocks'][axis];B=cut['blocks'][axis].matrix_from_rows_and_columns(permutation,permutation)
        Z=matrix(K,4,4)
        expected=block_matrix([[A,Z],[Z,A]]) if axis==0 else block_matrix([[A,d01*A],[Z,d11*A]])
        if B!=expected:raise ArithmeticError('original four-state transport does not match leaf tensor split')
        proofs.append(dict(axis=axis+2,original_reordered=B,split=expected,exact_identity=True))
    color=cut['relative_color_block'];mid=matrix(K,[[color[0,0],color[0,2]],[0,color[2,2]]]);c01=color[0,1];c11=color[1,1]
    if any(f.numerator().degree(K.ring().gen(2)) or f.denominator().degree(K.ring().gen(2)) for f in [c01,c11]):raise ArithmeticError('leaf color depends on X2')
    if c01!=1:raise ArithmeticError('actual leaf color01 is not1')
    color_expected=block_matrix([[mid,c01*mid],[matrix(K,2,2),c11*mid]])
    if color.matrix_from_rows_and_columns([0,2,1,3],[0,2,1,3])!=color_expected:raise ArithmeticError('original color tensor split failed')
    T=chart['third_axis_connection'];P=T.base_ring().ring();vv,nn,yy=map(T.base_ring(),P.gens())
    D11=vv**2*(yy-vv**2*nn**2)*(yy-1/(vv**4*nn**2));D01=-vv**8*nn**4*yy*(yy-vv**2*nn**2)/(vv**6*nn**4-1)
    Z16=matrix(T.base_ring(),16,16);full=block_matrix([[T,D01*T],[Z16,D11*T]])
    report=dict(knot='8_11',original_tensor_coordinates=[0,1,2,3],rational_quotient_dimension=32,
        exact_original_first_axis_quotient_rows=cut['report']['exact_original_source_row_identities'],exact_original_leaf_split_index_matrices=2,exact_original_leaf_split_color_matrix=True,
        index2_homogeneous_relations_retain_both_leaf_blocks=True,original_cross_0_3_1_3_2_3_retained=True,
        fixed_Ahat_target_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=T.base_ring(),base_connection=T,top_connection=D11*T,cross_connection=D01*T,full_quotient_connection=full,
        leaf_index_diagonal=D11,leaf_index_cross=D01,leaf_color_diagonal=c11,leaf_color_cross=c01,index_split_proofs=proofs,color_split_original=color,color_split_reordered=color_expected,
        source_artifacts=['component3_cut_quotient.sobj','component2_corrected_chart.sobj'],report=report),str(OUT/'component3_leaf_split.sobj'))
    (OUT/'component3_leaf_split.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
