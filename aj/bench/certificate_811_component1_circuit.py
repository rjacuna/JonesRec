"""Formal QQ(v,N) fixed-coordinate1 coefficient circuit lift.

Reconstruct source partial fractions from the recorded scalar reduction,
retain actual source color offdiagonals, then peel both signed N pole orbits.
Use the exact resonant10-parameter residual inverse. No fixed coefficient
zero or source/kernel/boundary conclusion is inferred from construction.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix
from certificate_811_local import OUT
from certificate_811_axis2_circuit import DAG


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    args=ap.parse_args();start=time.perf_counter()
    old=load(str(OUT/'axis3_coefficient_circuit_colors14.sobj'))
    scalar=load(str(OUT/'axis3_zero_orbit_formal.sobj'))
    lift=load(str(OUT/'component1_residual_universal.sobj'))
    selfjet=load(str(OUT/'component1_selfjet_universal.sobj'))
    K=old['field'];v,N=map(K,K.ring().gens());x0=v**2*N**2;p=1/(v**4*N**2);s=1/v**2;lam=1/v**2
    dag=DAG(K);dag.nodes=list(old['nodes']);dag.cache={node:i for i,node in enumerate(dag.nodes)}
    one=dag.leaf(1);zero=[dag.zero]*8
    def sum_nodes(xs):
        out=dag.zero
        for x in xs:out=dag.add(out,x)
        return out
    def row_matrix(row,A):
        return [sum_nodes([dag.mul(a,dag.leaf(A[i,j])) for i,a in enumerate(row)]) for j in range(A.ncols())]
    def row_node_scale(row,node):return [dag.mul(x,node) for x in row]
    def value(f,a):return f.numerator()(a)/f.denominator()(a)
    M0=scalar['connection'];Rp0,Rn0,S10,S20=scalar['matrix_decomposition']
    M1=lift['connection'];lambdaI,Rn1,S11,S21=lift['matrix_decomposition']
    def beta(j):return 1/(v**(2*j)*N**2)
    def positive(j):return v**(2*j)*N**2
    def d11(a):return v**2*(a-x0)*(a-p)
    def d01(a):return -v**8*N**4*a*(a-x0)/(v**6*N**4-1)
    def d01prime(a):return -v**8*N**4*(2*a-x0)/(v**6*N**4-1)
    at_negative={j:M0.apply_map(lambda f:value(f,beta(j))).change_ring(K) for j in range(3,15)}
    at_positive={j:M1.apply_map(lambda f:value(f,positive(j))).change_ring(K) for j in range(2,13)}
    inv_negative={j:old['connection_inverses'][j]/d11(beta(j)) for j in range(3,15)}
    # Closed actual colored-top product. The telescoping q-only factor
    # is checked separately by the source matrix; all point factors stay
    # small rational leaves instead of expanding the degree13 product.
    def diag_product_node(length,a=None,omitted=None):
        g=v**(-3*length**2-11*length)*N**(-6*length)*(v**(6+4*length)*N**4-1)/(v**6*N**4-1)
        out=dag.leaf(g)
        for i in range(2,length+2):
            alpha=positive(i)
            if i==omitted:out=dag.mul(out,dag.leaf(-(1-alpha**2)))
            else:out=dag.mul(out,dag.leaf(alpha if a is None else (1-alpha*a)/(alpha-a)))
        return out
    off_values={};off_residues={};off_infinity=[]
    for j in range(2,15):
        rows=[dag.zero];total=dag.zero
        for length in range(14):
            if length:rows.append(total)
            total=dag.add(total,diag_product_node(length,beta(j)))
        off_values[j]=rows
    total=dag.zero
    for color in range(14):
        off_infinity.append(total);total=dag.add(total,diag_product_node(color))
    for j in range(2,14):
        total=dag.zero;rows=[]
        for color in range(14):
            rows.append(total)
            if color>=j-1:total=dag.add(total,diag_product_node(color,positive(j),omitted=j))
        off_residues[j]=rows
    columns=[]
    for col in old['columns'][:args.colors]:
        r=col['color'];pieces={x['pole_orbit_index']:x['coefficient_nodes'] for x in col['moving_flux_pieces']}
        Czero=col['zero_flux_nodes'];srcinf=list(col['residual_nodes'][0]);srcbase=list(col['residual_nodes'][1])
        srcbase=dag.row_sub(srcbase,pieces.get(3,zero));srcneg={}
        for j,C in pieces.items():
            alpha=v**2*beta(j)
            srcinf=dag.row_add(srcinf,dag.row_scale(C,1/(x0-alpha)))
            scale=1/(v**2*p-alpha)-1/(x0-alpha)
            srcbase=dag.row_add(srcbase,dag.row_scale(row_matrix(C,Rp0),scale))
            srcneg[j]=dag.row_sub(dag.row_scale(row_matrix(C,at_negative[j]),1/v**2),pieces.get(j+1,zero))
        srcneg[2]=srcbase
        def source_at(a):
            row=list(srcinf)
            for j,C in srcneg.items():row=dag.row_add(row,dag.row_scale(C,1/(a-beta(j))))
            return row
        def B0_at(a):
            row=dag.row_scale(Czero,1/a-1/x0)
            for j,C in pieces.items():
                alpha=v**2*beta(j);row=dag.row_add(row,dag.row_scale(C,1/(a-alpha)-1/(x0-alpha)))
            return row
        def B0_shift_derivative_at(a):
            row=dag.row_scale(Czero,-v**2/(v**2*a)**2)
            for j,C in pieces.items():row=dag.row_add(row,dag.row_scale(C,-v**2/(v**2*a-v**2*beta(j))**2))
            return row
        negative={}
        for j,C in srcneg.items():
            negative[j]=row_node_scale(C,off_values[j][r])
            if j>=3:
                cross=dag.row_scale(row_matrix(pieces.get(j,zero),at_negative[j]),d01(beta(j))/v**2)
                negative[j]=dag.row_sub(negative[j],cross)
        Yp=dag.row_scale(B0_at(v**2*p),d01(p))
        negative[2]=dag.row_sub(negative[2],row_matrix(Yp,Rp0))
        positive_rows={j:row_node_scale(source_at(positive(j)),off_residues[j][r]) for j in range(2,r+1)}
        Binf=dag.row_scale(Czero,-1/x0)
        for j,C in pieces.items():Binf=dag.row_sub(Binf,dag.row_scale(C,1/(x0-v**2*beta(j))))
        rc=dag.row_sub(row_node_scale(srcinf,off_infinity[r]),dag.row_scale(Binf,-v**4*N**4/(v**6*N**4-1)))
        Bs=B0_at(v**2*s);Ys=dag.row_scale(Bs,d01(s))
        Ysp=dag.row_add(dag.row_scale(B0_shift_derivative_at(s),d01(s)),dag.row_scale(Bs,d01prime(s)))
        rs2=dag.row_scale(row_matrix(Ys,S20),-1)
        rs1=dag.row_scale(dag.row_add(row_matrix(Ys,S10),row_matrix(Ysp,S20)),-1)
        rb=negative[2];negative_pieces=[];positive_pieces=[]
        def subtract_local(C,alpha):
            nonlocal rc,rs1,rs2
            a=1/(v**2*s-alpha)-1/(x0-alpha)
            rs2=dag.row_sub(rs2,dag.row_scale(row_matrix(C,S21),a))
            rs1=dag.row_sub(rs1,dag.row_add(dag.row_scale(row_matrix(C,S11),a),
                                          dag.row_scale(row_matrix(C,S21),-v**2/(v**2*s-alpha)**2)))
            rc=dag.row_sub(rc,dag.row_scale(C,(1-lam)/(x0-alpha)))
        for j in range(r+1,2,-1):
            C=dag.row_scale(row_matrix(negative[j],inv_negative[j]),v**2)
            if j==3:rb=dag.row_add(rb,C)
            else:negative[j-1]=dag.row_add(negative[j-1],C)
            subtract_local(C,v**2*beta(j));negative_pieces.append(dict(pole_orbit_index=j,coefficient_nodes=C))
        for j in range(r,1,-1):
            C=dag.row_scale(positive_rows[j],-1)
            if j>2:
                positive_rows[j-1]=dag.row_sub(positive_rows[j-1],dag.row_scale(row_matrix(C,at_positive[j-1]),1/v**2))
            subtract_local(C,positive(j));positive_pieces.append(dict(pole_orbit_index=j,coefficient_nodes=C))
        parameters=row_matrix(rs1+rs2,selfjet['selfjet_inverse'])
        CL=parameters[:8];CZ=parameters[8:]
        predicted_constant=dag.row_add(row_matrix(CL,lift['linear_maps'][1]),row_matrix(CZ,lift['zero_maps'][1]))
        defects=[rb,row_matrix(CZ,lift['zero_pole_constraint']),dag.row_sub(rc,predicted_constant),zero]
        columns.append(dict(color=r,negative_flux_pieces=negative_pieces,positive_flux_pieces=positive_pieces,
          residual_parameter_nodes=parameters,source_partial_fraction_nodes=dict(infinity=srcinf,negative=srcneg),
          defect_nodes=defects,residual_nodes=[rc,rs1,rs2]))
        print(json.dumps(dict(phase='component1_coefficient_column',color=r,nodes=len(dag.nodes),seconds=time.perf_counter()-start)),flush=True)
    fixed=[]
    for group in range(4):
        row=list(zero)
        for col in columns:row=dag.row_add(row,row_node_scale(col['defect_nodes'][group],old['weight_nodes'][col['color']]))
        fixed.append(row)
    diagnostics=[]
    for vv,nn in [(2,3),(3,5),(5,7)]:
        values=dag.evaluate(1000003,[vv,nn]);nz=[(g,i) for g,row in enumerate(fixed) for i,node in enumerate(row) if values[node]]
        diagnostics.append(dict(v=vv,N=nn,prime=1000003,nonzero_defects=nz))
    report=dict(knot='8_11',state_coordinate=1,formal_parameters=['v','N'],colors=args.colors,
      dag_nodes=len(dag.nodes),rational_leaves=sum(n[0]=='rational_leaf' for n in dag.nodes),
      target_sha256=old['report']['target_sha256'],actual_scalar_color_prefactor_retained=True,
      source_partial_fraction_reconstruction='from scalar source residues, using recorded small structural pole profiles',
      residual_solver='full self1/self2 jet inverse; remaining base/zero/infinity conditions',
      modular_diagnostics=diagnostics,characteristic_zero_fixed_target_zeros_proved=False,
      full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,nodes=dag.nodes,columns=columns,operator_nodes=old['operator_nodes'],weight_nodes=old['weight_nodes'],
      fixed_target_defect_nodes=fixed,source_artifact='axis3_coefficient_circuit_colors14.sobj',
      universal_proof_artifact='component1_residual_universal.sobj',
      residual_inverse_artifact='component1_selfjet_universal.sobj',report=report),str(OUT/f'component1_coefficient_circuit_colors{args.colors}.sobj'))
    (OUT/f'component1_coefficient_circuit_colors{args.colors}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
