"""Corrected coupled third-axis reduction as a QQ(v,N) coefficient circuit.

The original Ahat coefficients and color gauge are retained explicitly.
Only universal connection matrices and individual rational leaves are
normalized. Coefficient-zero assertions are diagnostics until a bounded
characteristic-zero replay is exported. The output is NOT an AnnAll proof.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_axis2_circuit import DAG
from pretty import load as load_operator


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--colors',type=int,default=14)
    args=ap.parse_args();start=time.perf_counter()
    filename=OUT/'component2_second_coefficient_circuit_colors14_compact.sobj'
    if not filename.exists():filename=OUT/'component2_second_coefficient_circuit_colors14.sobj'
    source=load(str(filename))
    chart=load(str(OUT/'component2_corrected_chart.sobj'))
    law=load(str(OUT/'component2_corrected_zero_orbit_formal.sobj'))
    P=PolynomialRing(QQ,names=('v','N'));K=P.fraction_field();v,N=map(K,P.gens())
    dag=DAG(K);one=dag.leaf(1);dimension=16
    projector=chart['projector'].matrix_from_columns(chart['kept_indices']).apply_map(
        lambda f:K(f.numerator()(v,N,K(1)))/f.denominator()(v,N,K(1))).change_ring(K)
    p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    Rp,Rn,S1,S2=law['matrix_decomposition'];M=law['connection'];Z=law['zero_pole_constraint']
    def rowsum(rows):
        out=[dag.zero]*dimension
        for row in rows:out=dag.row_add(out,row)
        return out
    def row_matrix(row,A):
        return [sum_nodes([dag.mul(a,dag.leaf(A[i,j])) for i,a in enumerate(row)])
                for j in range(A.ncols())]
    def sum_nodes(nodes):
        out=dag.zero
        for node in nodes:out=dag.add(out,node)
        return out
    def poly_substitute(poly,j):
        # Laurent substitution X3=v^-2j N^-2, performed as one sparse
        # polynomial conversion rather than incremental field summation.
        terms={}
        for exponent,c in poly.dict().items():
            e=(int(exponent[0])-2*j*int(exponent[2]),
               int(exponent[1])-2*int(exponent[2]))
            terms[e]=terms.get(e,QQ(0))+c
        if not terms:return K(0)
        mv=min(e[0] for e in terms);mn=min(e[1] for e in terms)
        return K(P({(a-mv,b-mn):c for (a,b),c in terms.items()}))*v**mv*N**mn
    def substitute(f,j):
        return poly_substitute(f.numerator(),j)/poly_substitute(f.denominator(),j)
    def infinity(f):
        num=f.numerator();den=f.denominator()
        dn=num.degree(num.parent().gen(2));dd=den.degree(den.parent().gen(2))
        if dn>dd:raise ArithmeticError('unbounded individual source circuit leaf')
        if dn<dd:return K(0)
        def leading(poly,d):return P({(int(e[0]),int(e[1])):c
                                     for e,c in poly.dict().items() if e[2]==d})
        return K(leading(num,dn))/leading(den,dd)
    # All source outputs are linear in one source-factor leaf. Remove
    # all such leaves before taking residues; f_r supplies the pole.
    gauge_factors={c['source_factor'] for c in source['columns']}
    gauge_ids={i for i,node in enumerate(source['nodes']) if node[0]=='rational_leaf'
               and node[1] in gauge_factors}
    # Audit exact linearity in the distinguished global source gauges.
    # A hash-consed leaf can also occur as a connection coefficient; this
    # degree check rejects an accidental additional gauge replacement.
    degrees=[]
    for i,node in enumerate(source['nodes']):
        if node[0]=='rational_leaf':
            degrees.append(None if not node[1] else int(i in gauge_ids and node[1]!=1))
        elif node[0]=='mul':
            a,b=(degrees[j] for j in node[1:]);degrees.append(None if a is None or b is None else a+b)
        else:
            a,b=(degrees[j] for j in node[1:])
            if a is not None and b is not None and a!=b:raise ArithmeticError('source DAG mixes gauge degrees')
            degrees.append(b if a is None else a)
    for col in source['columns']:
        if any(degrees[i] not in [None,int(col['color']!=0)] for i in col['remainder_nodes']):
            raise ArithmeticError('source coefficient is not exactly linear in its global gauge')
    leaf_cache={};independent_cache={}
    def mapped(j):
        out=[]
        for i,node in enumerate(source['nodes']):
            if i in gauge_ids:out.append(one);continue
            if node[0]=='rational_leaf':
                f=node[1]
                if i not in independent_cache:
                    independent_cache[i]=all(e[2]==0 for poly in [f.numerator(),f.denominator()] for e in poly.dict())
                independent=independent_cache[i]
                key=(i,None if independent else j)
                if key not in leaf_cache:
                    f=infinity(f) if j is None or independent else substitute(f,j)
                    leaf_cache[key]=dag.leaf(f)
                out.append(leaf_cache[key])
            elif node[0]=='add':out.append(dag.add(out[node[1]],out[node[2]]))
            else:out.append(dag.mul(out[node[1]],out[node[2]]))
        return out
    maps={}
    for j in [None]+list(range(2,args.colors+1)):
        maps[j]=mapped(j)
        print(json.dumps(dict(phase='source_circuit_parameter_map',pole=j,nodes=len(dag.nodes),
                              seconds=time.perf_counter()-start)),flush=True)
    def gauge_residue(color,j):
        beta=1/(v**(2*j)*N**2)
        numerator=K(1);denominator=v**(2*j)*N**2
        for i in range(1,color+1):
            numerator*=v**(2*i)*N**2-beta
            if i+1!=j:denominator*=v**(2*(i+1-j))-1
        return numerator/denominator
    def gauge_infinity(color):
        return (-1)**color*v**(-color*(color+3))*N**(-2*color)
    # Small formal matrices, common to every color.
    inverses={}
    for j in range(3,args.colors+1):
        beta=1/(v**(2*j)*N**2)
        inverses[j]=M.apply_map(lambda f:f.numerator()(beta)/f.denominator()(beta)).change_ring(K).inverse()
        print(json.dumps(dict(phase='third_connection_inverse',pole=j,seconds=time.perf_counter()-start)),flush=True)
    columns=[]
    for col in source['columns'][:args.colors]:
        color=col['color'];indices=col['remainder_nodes']
        moving={j:dag.row_scale(row_matrix([maps[j][i] for i in indices],projector),gauge_residue(color,j))
                for j in range(2,color+2)}
        rc=dag.row_scale(row_matrix([maps[None][i] for i in indices],projector),gauge_infinity(color))
        initial_negative={j:list(row) for j,row in moving.items()};initial_constant=list(rc)
        rb=moving.get(2,[dag.zero]*dimension);rs1=[dag.zero]*dimension;rs2=[dag.zero]*dimension;pieces=[]
        for j in range(color+1,2,-1):
            beta=1/(v**(2*j)*N**2);alpha=v**2*beta
            C=dag.row_scale(row_matrix(moving[j],inverses[j]),v**2)
            if j==3:rb=dag.row_add(rb,C)
            else:moving[j-1]=dag.row_add(moving[j-1],C)
            base_scale=1/(v**2*p-alpha)-1/(x0-alpha)
            self_scale=1/(v**2*s-alpha)-1/(x0-alpha)
            rb=dag.row_sub(rb,dag.row_scale(row_matrix(C,Rp),base_scale))
            rs2=dag.row_sub(rs2,dag.row_scale(row_matrix(C,S2),self_scale))
            rs1=dag.row_sub(rs1,dag.row_add(dag.row_scale(row_matrix(C,S1),self_scale),
                dag.row_scale(row_matrix(C,S2),-v**2/(v**2*s-alpha)**2)))
            rc=dag.row_sub(rc,dag.row_scale(C,1/(x0-alpha)))
            pieces.append(dict(pole_orbit_index=j,coefficient_nodes=C))
        C0=dag.row_scale(rc,x0)
        defects=[row_matrix(C0,Z),dag.row_sub(rb,row_matrix(C0,law['residual_maps'][1])),
                 dag.row_sub(rs1,row_matrix(C0,law['residual_maps'][2])),
                 dag.row_sub(rs2,row_matrix(C0,law['residual_maps'][3]))]
        columns.append(dict(color=color,moving_flux_pieces=pieces,zero_flux_nodes=C0,
                            residual_nodes=[rc,rb,rs1,rs2],defect_nodes=defects,
                            initial_negative_residue_nodes=initial_negative,initial_constant_nodes=initial_constant))
        print(json.dumps(dict(phase='third_coefficient_column',color=color,nodes=len(dag.nodes),
                              seconds=time.perf_counter()-start)),flush=True)
    op,_=load_operator('8_11','A');order=max(b for b,j,e in op)
    operator_nodes=[];weights=[]
    for color in range(args.colors):
        terms={(-2*e,-2*j):QQ(c) for (b,j,e),c in op.items() if b==color}
        mv=min(e[0] for e in terms);mn=min(e[1] for e in terms)
        polynomial=P({(a-mv,b-mn):c for (a,b),c in terms.items()})
        a=K(polynomial)*v**mv*N**mn;operator_nodes.append(dag.leaf(a))
        gamma=N**(-4*color)*v**(-2*color**2)*(v**2*N**2-1)/(v**(2*color+2)*N**2-1)
        weights.append(dag.mul(operator_nodes[-1],dag.leaf(gamma)))
    defects=[]
    for group in range(4):
        defects.append(rowsum([[dag.mul(weights[c['color']],node) for node in c['defect_nodes'][group]]
                               for c in columns]))
    # Fast modular diagnostics only. These do NOT discharge coefficient
    # identities over QQ(v,N), nor justify the source pole profile.
    checks=[]
    for vv,nn in [(2,3),(3,5),(5,7)]:
        values=dag.evaluate(1000003,[vv,nn])
        nonzero=[(g,i) for g,row in enumerate(defects) for i,nid in enumerate(row) if values[nid]]
        checks.append(dict(v=vv,N=nn,prime=1000003,nonzero_defects=nonzero))
    report=dict(knot='8_11',component='coupled components0,2 correctedchart16',colors=args.colors,
                formal_parameters=['v','N'],dag_nodes=len(dag.nodes),
                rational_leaves=sum(n[0]=='rational_leaf' for n in dag.nodes),
                stored_Ahat_order=order,operator_terms=len(op),
                target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                actual_scalar_color_prefactor_retained=True,
                universal_zero_orbit_exact_identities=256,modular_diagnostics=checks,
                source_third_pole_profile_proved=False,characteristic_zero_defect_zeros_proved=False,
                full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    stem=f'component2_third_coefficient_circuit_colors{args.colors}'
    save(dict(field=K,nodes=dag.nodes,columns=columns,operator_nodes=operator_nodes,
              weight_nodes=weights,fixed_target_defect_nodes=defects,
              connection_inverses=inverses,source_gauge_leaf_ids=sorted(gauge_ids),
              source_artifact='component2_second_coefficient_circuit_colors14.sobj',
              initial_projector=projector,initial_projector_flux_artifact='component2_corrected_chart.sobj',
              universal_proof_artifact='component2_corrected_zero_orbit_formal.sobj',report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
